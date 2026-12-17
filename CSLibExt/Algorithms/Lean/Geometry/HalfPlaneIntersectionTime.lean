/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersection
import CSLibExt.Algorithms.Lean.Geometry.ConvexHull
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Half-plane intersection in `O(n log n)`

`exists_halfPlaneIntersection_nlogn`: there is a constant `C` such that, for each positive `n`,
one algebraic computation tree on the `3 * n` coefficients of `n` proper closed half-planes
reaches, on every input, a leaf whose label returns the exact intersection, tagged as empty, a
point, a segment, a ray, a line, or a region with nonempty interior and at most `n` edges. The
vertices on the path and the output coordinate slots number at most `C * n * (1 + ⌈log₂ n⌉)`;
the proof takes `C = 150000`.

## Proof outline

The algorithm is a query program in `Cslib.FreeM` whose queries are sign tests of arithmetic
expressions in the coefficients, compiled into a tree. A test computes its expression afresh on
the path and branches on its sign, and a division first tests its divisor, so every reached
instruction is defined. At the end, the tree computes each output coordinate and the leaf label
names its register. The tree's cost is therefore at most `513` vertices per query, `49` per output
slot, and one for the leaf.

* The half-planes are split into those bounding `y` from above (`b > 0`), those bounding it from
  below (`b < 0`), and the vertical ones (`b = 0`), which bound `x` from the left or the right.
* In each non-vertical family, the boundary lines are sorted by slope and intercept with CSLib's
  merge sort, and one line per slope is kept. The envelope of the family is then read off the
  lower chain `lowerHull` of the dual points (slope, intercept), computed by the monotone-chain
  scan.
* The two envelopes are swept from left to right. In each cell met by the sweep, at most one line
  of each family is active, and the intersection there is bounded by these lines and the vertical
  bounds; clipping it gives at most ten anchor points and ray directions.
* The intersection is the sum of the convex hull of all anchors and the cone of all rays. A last
  pass decides whether this set is empty, a point, a segment, a ray, a line or has nonempty
  interior.

The program makes at most `6 n ⌈log₂ n⌉ + 140 n + 126` queries, by CSLib's merge sort bound and
`lowerHull_time_le`, and returns at most `40 n + 44` slots. The midpoint of an edge of a
two-dimensional intersection is not an interior point, so some input inequality is tight there,
and then at both ends of the edge; the edge is therefore the section of the intersection by that
input's boundary line, and there are at most `n` edges.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 6, pp. 37–43)][mount2020cmsc754]:
  the problem, the bounds of `n` sides and `O(n log n)` time, and the duality between envelopes
  and hull chains.
* [*Casting a polyhedron*, course slides, Geometric Algorithms, Utrecht University
  (slides 24–42)][utrecht2023casting]: sorting by slope, one scan per family, a left-to-right scan
  intersecting the two chains, and the vertical half-planes as bounds on `x`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

namespace HalfPlaneTree

open Set AlgebraicComputationTree TimeM

/-! ## Arithmetic expressions over the inputs -/

/-- Expressions over `N` input coordinates, mirroring the tree's instruction forms. -/
private inductive Expr (N : ℕ) where
  | var (j : Fin N)
  | bin (op : BinaryOp) (a b : Expr N)
  | cst (op : BinaryOp) (c : ℝ) (b : Expr N)

/-- The real operation of a binary operator, with Lean's convention `a / 0 = 0`. -/
private noncomputable def opApp : BinaryOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

/-- Vertices used to compile one operator; a division also tests its divisor. -/
private def opCost : BinaryOp → ℕ
  | .div => 2
  | _ => 1

namespace Expr

/-- Value of an expression. -/
private noncomputable def eval {N : ℕ} (x : Fin N → ℝ) : Expr N → ℝ
  | var j => x j
  | bin op a b => opApp op (a.eval x) (b.eval x)
  | cst op c b => opApp op c (b.eval x)

/-- Number of tree vertices used to compute an expression. -/
private def cost {N : ℕ} : Expr N → ℕ
  | var _ => 0
  | bin op a b => a.cost + b.cost + opCost op
  | cst op _ b => b.cost + opCost op

end Expr

/-! ## References to inputs and to earlier results -/

/-- An input coordinate, or the result computed at a given depth of the path. -/
private abbrev Ref (N : ℕ) := Fin N ⊕ ℕ

/-- The operand denoted by a reference at depth `m`; results are indexed newest first. -/
private def resolve {N : ℕ} (j₀ : Fin N) (m : ℕ) : Ref N → Fin N ⊕ Fin m
  | .inl j => .inl j
  | .inr t => if h : t < m then .inr ⟨m - 1 - t, by omega⟩ else .inl j₀

/-- A reference is available at depth `m`. -/
private def refValid {N : ℕ} (m : ℕ) : Ref N → Prop
  | .inl _ => True
  | .inr t => t < m

/-- The value read through a reference. -/
private def refVal {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) {m : ℕ} (r : Fin m → ℝ) (ρ : Ref N) : ℝ :=
  Sum.elim x r (resolve j₀ m ρ)

private theorem refValid_mono {N : ℕ} {m m' : ℕ} (h : m ≤ m') {ρ : Ref N} (hρ : refValid m ρ) :
    refValid m' ρ := by
  rcases ρ with j | t
  · trivial
  · exact lt_of_lt_of_le hρ h

private theorem refVal_cons {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) {m : ℕ} (r : Fin m → ℝ) (z : ℝ)
    {ρ : Ref N} (hρ : refValid m ρ) :
    refVal j₀ x (Fin.cons z r : Fin (m + 1) → ℝ) ρ = refVal j₀ x r ρ := by
  rcases ρ with j | t
  · rfl
  · simp only [refValid] at hρ
    have h1 : t < m + 1 := by omega
    simp only [refVal, resolve, hρ, h1, dite_true, Sum.elim_inr]
    have : (⟨m + 1 - 1 - t, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨m - 1 - t, by omega⟩ := by
      ext; simp; omega
    rw [this, Fin.cons_succ]

private theorem refVal_new {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) {m : ℕ} (r : Fin m → ℝ) (z : ℝ) :
    refVal j₀ x (Fin.cons z r : Fin (m + 1) → ℝ) (.inr m) = z := by
  simp only [refVal, resolve, Nat.lt_succ_self, dite_true, Sum.elim_inr]
  have : (⟨m + 1 - 1 - m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
  rw [this, Fin.cons_zero]

/-- Later register states keep the values of all earlier references. -/
private def Ext {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) {m m' : ℕ} (r : Fin m → ℝ) (r' : Fin m' → ℝ) :
    Prop :=
  m ≤ m' ∧ ∀ ρ : Ref N, refValid m ρ → refVal j₀ x r' ρ = refVal j₀ x r ρ

private theorem Ext.rfl' {N : ℕ} {j₀ : Fin N} {x : Fin N → ℝ} {m : ℕ} (r : Fin m → ℝ) :
    Ext j₀ x r r :=
  ⟨le_rfl, fun _ _ => rfl⟩

private theorem Ext.trans' {N : ℕ} {j₀ : Fin N} {x : Fin N → ℝ} {m m' m'' : ℕ} {r : Fin m → ℝ}
    {r' : Fin m' → ℝ} {r'' : Fin m'' → ℝ} (h : Ext j₀ x r r') (h' : Ext j₀ x r' r'') :
    Ext j₀ x r r'' :=
  ⟨h.1.trans h'.1, fun ρ hρ => (h'.2 ρ (refValid_mono h.1 hρ)).trans (h.2 ρ hρ)⟩

private theorem Ext.cons' {N : ℕ} {j₀ : Fin N} {x : Fin N → ℝ} {m : ℕ} (r : Fin m → ℝ) (z : ℝ) :
    Ext j₀ x r (Fin.cons z r : Fin (m + 1) → ℝ) :=
  ⟨Nat.le_succ m, fun _ hρ => refVal_cons j₀ x r z hρ⟩

/-! ## Labelled trees -/

/-- A program together with its leaf labels. -/
private abbrev Node (N m : ℕ) := (p : Program N m) × HalfPlaneOutput.Labels N p

private def computeNode {N m : ℕ} (i : Instruction N m) (nd : Node N (m + 1)) : Node N m :=
  ⟨.compute i nd.1, .compute nd.2⟩

private def branchNode {N m : ℕ} (t : SignTest) (a : Fin N ⊕ Fin m) (y no : Node N m) : Node N m :=
  ⟨.branch t a y.1 no.1, .branch y.2 no.2⟩

private def leafNode {N m : ℕ} (sh : HalfPlaneShape (Fin N ⊕ Fin m)) : Node N m :=
  ⟨.leaf true, .leaf sh⟩

/-- A successful run of a labelled tree with the given cost, output and slot count. -/
private def Good {N : ℕ} (x : Fin N → ℝ) {m : ℕ} (r : Fin m → ℝ) (nd : Node N m) (b : Bool) (s : ℕ)
    (sh : HalfPlaneShape ℝ) (w : ℕ) : Prop :=
  ∃ run : nd.1.Evaluates x r b s, HalfPlaneOutput.Returns x run nd.2 sh w

private theorem good_compute {N m : ℕ} {x : Fin N → ℝ} {r : Fin m → ℝ} {i : Instruction N m} {z : ℝ}
    (hi : i.Evaluates x r z) {nd : Node N (m + 1)} {b : Bool} {s : ℕ} {sh : HalfPlaneShape ℝ}
    {w : ℕ} (h : Good x (Fin.cons z r) nd b s sh w) :
    Good x r (computeNode i nd) b (s + 1) sh w := by
  obtain ⟨run, ret⟩ := h
  exact ⟨.compute hi run, .compute hi run ret⟩

private theorem good_yes {N m : ℕ} {x : Fin N → ℝ} {r : Fin m → ℝ} {t : SignTest}
    {a : Fin N ⊕ Fin m}
    (ht : t.Holds (Sum.elim x r a)) {y no : Node N m} {b : Bool} {s : ℕ}
    {sh : HalfPlaneShape ℝ} {w : ℕ} (h : Good x r y b s sh w) :
    Good x r (branchNode t a y no) b (s + 1) sh w := by
  obtain ⟨run, ret⟩ := h
  exact ⟨.yes ht run, .yes ht run ret⟩

private theorem good_no {N m : ℕ} {x : Fin N → ℝ} {r : Fin m → ℝ} {t : SignTest} {a : Fin N ⊕ Fin m}
    (ht : ¬ t.Holds (Sum.elim x r a)) {y no : Node N m} {b : Bool} {s : ℕ}
    {sh : HalfPlaneShape ℝ} {w : ℕ} (h : Good x r no b s sh w) :
    Good x r (branchNode t a y no) b (s + 1) sh w := by
  obtain ⟨run, ret⟩ := h
  exact ⟨.no ht run, .no ht run ret⟩

private theorem good_leaf {N m : ℕ} (x : Fin N → ℝ) (r : Fin m → ℝ)
    (sh : HalfPlaneShape (Fin N ⊕ Fin m)) :
    Good x r (leafNode sh) true 1 (sh.map (Sum.elim x r)) sh.slots :=
  ⟨.leaf r true, .leaf r true sh⟩

/-! ## Compiling expressions -/

/-- One operator; a division first tests its divisor and yields `0` when it vanishes. -/
private noncomputable def emitBin {N m : ℕ} (op : BinaryOp) (a b : Fin N ⊕ Fin m)
    (nd : Node N (m + 1)) : Node N m :=
  match op with
  | .div => branchNode .zero b (computeNode (.constant .mul 0 b) nd)
      (computeNode (.binary .div a b) nd)
  | op => computeNode (.binary op a b) nd

/-- One operator with a constant left operand, guarded like `emitBin`. -/
private noncomputable def emitCst {N m : ℕ} (op : BinaryOp) (c : ℝ) (b : Fin N ⊕ Fin m)
    (nd : Node N (m + 1)) : Node N m :=
  match op with
  | .div => branchNode .zero b (computeNode (.constant .mul 0 b) nd)
      (computeNode (.constant .div c b) nd)
  | op => computeNode (.constant op c b) nd

private theorem good_emitBin {N m : ℕ} {x : Fin N → ℝ} {r : Fin m → ℝ} (op : BinaryOp)
    (a b : Fin N ⊕ Fin m) (nd : Node N (m + 1)) {bb : Bool} {s : ℕ} {sh : HalfPlaneShape ℝ}
    {w : ℕ} (h : Good x (Fin.cons (opApp op (Sum.elim x r a) (Sum.elim x r b)) r) nd bb s sh w) :
    Good x r (emitBin op a b nd) bb (s + opCost op) sh w := by
  cases op with
  | add => exact good_compute (.binary (.add _ _)) h
  | sub => exact good_compute (.binary (.sub _ _)) h
  | mul => exact good_compute (.binary (.mul _ _)) h
  | div =>
    by_cases hb : Sum.elim x r b = 0
    · have h' : Good x (Fin.cons (0 * Sum.elim x r b) r) nd bb s sh w := by
        simpa [opApp, hb] using h
      exact good_yes (.zero hb) (good_compute (.constant (.mul _ _)) h')
    · refine good_no (fun hh => ?_) (good_compute (.binary (.div _ _ hb)) h)
      cases hh
      exact hb ‹_›

private theorem good_emitCst {N m : ℕ} {x : Fin N → ℝ} {r : Fin m → ℝ} (op : BinaryOp) (c : ℝ)
    (b : Fin N ⊕ Fin m) (nd : Node N (m + 1)) {bb : Bool} {s : ℕ} {sh : HalfPlaneShape ℝ}
    {w : ℕ} (h : Good x (Fin.cons (opApp op c (Sum.elim x r b)) r) nd bb s sh w) :
    Good x r (emitCst op c b nd) bb (s + opCost op) sh w := by
  cases op with
  | add => exact good_compute (.constant (.add _ _)) h
  | sub => exact good_compute (.constant (.sub _ _)) h
  | mul => exact good_compute (.constant (.mul _ _)) h
  | div =>
    by_cases hb : Sum.elim x r b = 0
    · have h' : Good x (Fin.cons (0 * Sum.elim x r b) r) nd bb s sh w := by
        simpa [opApp, hb] using h
      exact good_yes (.zero hb) (good_compute (.constant (.mul _ _)) h')
    · refine good_no (fun hh => ?_) (good_compute (.constant (.div _ _ hb)) h)
      cases hh
      exact hb ‹_›

/-- Compile an expression, then continue with a reference to its value. -/
private noncomputable def Expr.compile {N : ℕ} (j₀ : Fin N) :
    Expr N → (m : ℕ) → (Ref N → (m' : ℕ) → Node N m') → Node N m
  | .var j, m, k => k (.inl j) m
  | .bin op a b, m, k => a.compile j₀ m fun ra m₁ => b.compile j₀ m₁ fun rb m₂ =>
      emitBin op (resolve j₀ m₂ ra) (resolve j₀ m₂ rb) (k (.inr m₂) (m₂ + 1))
  | .cst op c b, m, k => b.compile j₀ m fun rb m₂ =>
      emitCst op c (resolve j₀ m₂ rb) (k (.inr m₂) (m₂ + 1))

private theorem Expr.compile_spec {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) (e : Expr N) :
    ∀ {m : ℕ} (r : Fin m → ℝ) (k : Ref N → (m' : ℕ) → Node N m')
      (Q : Bool → ℕ → HalfPlaneShape ℝ → ℕ → Prop),
      (∀ (m' : ℕ) (r' : Fin m' → ℝ) (ρ : Ref N), Ext j₀ x r r' → refValid m' ρ →
        refVal j₀ x r' ρ = e.eval x →
        ∃ b s sh w, Good x r' (k ρ m') b s sh w ∧ Q b (s + e.cost) sh w) →
      ∃ b s sh w, Good x r (e.compile j₀ m k) b s sh w ∧ Q b s sh w := by
  induction e with
  | var j =>
    intro m r k Q hk
    obtain ⟨b, s, sh, w, hg, hq⟩ := hk m r (.inl j) (Ext.rfl' r) trivial rfl
    exact ⟨b, s, sh, w, hg, by simpa [Expr.cost] using hq⟩
  | bin op a b iha ihb =>
    intro m r k Q hk
    refine iha r _ Q fun m₁ r₁ ρa h₁ hva hea => ?_
    refine ihb r₁ _ (fun bb s sh w => Q bb (s + a.cost) sh w) fun m₂ r₂ ρb h₂ hvb heb => ?_
    obtain ⟨bb, s, sh, w, hg, hq⟩ := hk (m₂ + 1) (Fin.cons (opApp op (a.eval x) (b.eval x)) r₂)
      (.inr m₂) ((h₁.trans' h₂).trans' (Ext.cons' r₂ _)) (Nat.lt_succ_self m₂)
      (refVal_new j₀ x r₂ _)
    have hA : Sum.elim x r₂ (resolve j₀ m₂ ρa) = a.eval x := (h₂.2 ρa hva).trans hea
    have hB : Sum.elim x r₂ (resolve j₀ m₂ ρb) = b.eval x := heb
    refine ⟨bb, s + opCost op, sh, w, good_emitBin op _ _ _ (by rw [hA, hB]; exact hg), ?_⟩
    have hc : s + (Expr.bin op a b).cost = s + opCost op + b.cost + a.cost := by
      simp only [Expr.cost]; omega
    rw [← hc]; exact hq
  | cst op c b ihb =>
    intro m r k Q hk
    refine ihb r _ Q fun m₂ r₂ ρb h₂ hvb heb => ?_
    obtain ⟨bb, s, sh, w, hg, hq⟩ := hk (m₂ + 1) (Fin.cons (opApp op c (b.eval x)) r₂)
      (.inr m₂) (h₂.trans' (Ext.cons' r₂ _)) (Nat.lt_succ_self m₂) (refVal_new j₀ x r₂ _)
    have hB : Sum.elim x r₂ (resolve j₀ m₂ ρb) = b.eval x := heb
    refine ⟨bb, s + opCost op, sh, w, good_emitCst op c _ _ (by rw [hB]; exact hg), ?_⟩
    have hc : s + (Expr.cst op c b).cost = s + opCost op + b.cost := by
      simp only [Expr.cost]; omega
    rw [← hc]; exact hq

/-- Compile a list of expressions; the continuation receives a reference for each of them. -/
private noncomputable def compileList {N : ℕ} (j₀ : Fin N) :
    List (Expr N) → (m : ℕ) → ((Expr N → Ref N) → (m' : ℕ) → Node N m') → Node N m
  | [], m, k => k (fun _ => .inl j₀) m
  | e :: es, m, k => e.compile j₀ m fun ρ m₁ => compileList j₀ es m₁ fun σ m₂ =>
      k (open Classical in Function.update σ e ρ) m₂

open Classical in
private theorem compileList_spec {N : ℕ} (j₀ : Fin N) (x : Fin N → ℝ) (es : List (Expr N)) :
    ∀ {m : ℕ} (r : Fin m → ℝ) (k : (Expr N → Ref N) → (m' : ℕ) → Node N m')
      (Q : Bool → ℕ → HalfPlaneShape ℝ → ℕ → Prop),
      (∀ (m' : ℕ) (r' : Fin m' → ℝ) (σ : Expr N → Ref N), Ext j₀ x r r' →
        (∀ e ∈ es, refValid m' (σ e) ∧ refVal j₀ x r' (σ e) = e.eval x) →
        ∃ b s sh w, Good x r' (k σ m') b s sh w ∧ Q b (s + (es.map Expr.cost).sum) sh w) →
      ∃ b s sh w, Good x r (compileList j₀ es m k) b s sh w ∧ Q b s sh w := by
  induction es with
  | nil =>
    intro m r k Q hk
    obtain ⟨b, s, sh, w, hg, hq⟩ := hk m r _ (Ext.rfl' r) (by simp)
    exact ⟨b, s, sh, w, hg, by simpa using hq⟩
  | cons e es ih =>
    intro m r k Q hk
    refine e.compile_spec j₀ x r _ Q fun m₁ r₁ ρ h₁ hv he => ?_
    refine ih r₁ _ (fun b s sh w => Q b (s + e.cost) sh w) fun m₂ r₂ σ h₂ hσ => ?_
    have hσ' : ∀ e' ∈ e :: es, refValid m₂ (Function.update σ e ρ e') ∧
        refVal j₀ x r₂ (Function.update σ e ρ e') = e'.eval x := by
      intro e' he'
      by_cases hee : e' = e
      · subst hee
        rw [Function.update_self]
        exact ⟨refValid_mono h₂.1 hv, (h₂.2 ρ hv).trans he⟩
      · rw [Function.update_of_ne hee]
        exact hσ e' (List.mem_of_ne_of_mem hee he')
    obtain ⟨b, s, sh, w, hg, hq⟩ := hk m₂ r₂ (Function.update σ e ρ) (h₁.trans' h₂) hσ'
    refine ⟨b, s, sh, w, hg, ?_⟩
    have hc : s + ((e :: es).map Expr.cost).sum = s + (es.map Expr.cost).sum + e.cost := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [← hc]; exact hq

/-! ## Shapes -/

/-- All scalars stored in a shape, two per point or direction. -/
private def shapeList {α : Type*} : HalfPlaneShape α → List α
  | .empty => []
  | .point p => [p.1, p.2]
  | .segment p q => [p.1, p.2, q.1, q.2]
  | .ray p v => [p.1, p.2, v.1, v.2]
  | .line p v => [p.1, p.2, v.1, v.2]
  | .polygon ps vs => (ps ++ vs).flatMap fun p => [p.1, p.2]

private theorem length_shapeList {α : Type*} (s : HalfPlaneShape α) :
    (shapeList s).length = s.slots := by
  cases s with
  | empty => rfl
  | point p => rfl
  | segment p q => rfl
  | ray p v => rfl
  | line p v => rfl
  | polygon ps vs =>
    simp only [shapeList, HalfPlaneShape.slots, List.length_flatMap, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.length_append]
    ring

private theorem map_congr_shape {α β : Type*} (s : HalfPlaneShape α) (f g : α → β)
    (h : ∀ a ∈ shapeList s, f a = g a) : s.map f = s.map g := by
  cases s with
  | empty => rfl
  | point p =>
    simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [HalfPlaneShape.map, Prod.map, h.1, h.2]
  | segment p q =>
    simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [HalfPlaneShape.map, Prod.map, h.1, h.2.1, h.2.2.1, h.2.2.2]
  | ray p v =>
    simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [HalfPlaneShape.map, Prod.map, h.1, h.2.1, h.2.2.1, h.2.2.2]
  | line p v =>
    simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [HalfPlaneShape.map, Prod.map, h.1, h.2.1, h.2.2.1, h.2.2.2]
  | polygon ps vs =>
    simp only [shapeList, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    have key : ∀ p ∈ ps ++ vs, Prod.map f f p = Prod.map g g p := by
      intro p hp
      rw [List.mem_append] at hp
      ext
      · exact h p.1 ⟨p, hp, Or.inl rfl⟩
      · exact h p.2 ⟨p, hp, Or.inr rfl⟩
    simp only [HalfPlaneShape.map, HalfPlaneShape.polygon.injEq]
    constructor
    · exact List.map_congr_left fun p hp => key p (List.mem_append_left _ hp)
    · exact List.map_congr_left fun p hp => key p (List.mem_append_right _ hp)

private theorem map_map_shape {α β γ : Type*} (s : HalfPlaneShape α) (f : α → β) (g : β → γ) :
    (s.map f).map g = s.map (g ∘ f) := by
  cases s <;> simp [HalfPlaneShape.map, Prod.map, Function.comp_def]

private theorem slots_map_shape {α β : Type*} (s : HalfPlaneShape α) (f : α → β) :
    (s.map f).slots = s.slots := by
  cases s <;> simp [HalfPlaneShape.map, HalfPlaneShape.slots]

/-- Compile every coordinate of a shape and end in a leaf labelled by their registers. -/
private noncomputable def compileShape {N K : ℕ} (j₀ : Fin N)
    (s : HalfPlaneShape {e : Expr N // e.cost ≤ K})
    (m : ℕ) : Node N m :=
  compileList j₀ ((shapeList s).map Subtype.val) m fun σ m' =>
    leafNode (s.map fun e => resolve j₀ m' (σ e.1))

private theorem sum_cost_le {N K : ℕ} (l : List {e : Expr N // e.cost ≤ K}) :
    ((l.map Subtype.val).map Expr.cost).sum ≤ K * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := e.2
    nlinarith

private theorem compileShape_spec {N K : ℕ} (j₀ : Fin N) (x : Fin N → ℝ)
    (s : HalfPlaneShape {e : Expr N // e.cost ≤ K}) {m : ℕ} (r : Fin m → ℝ) :
    ∃ b st, Good x r (compileShape j₀ s m) b st (s.map fun e => e.1.eval x) s.slots ∧
      st ≤ K * s.slots + 1 := by
  obtain ⟨b, st, sh, w, hg, hq⟩ := compileList_spec j₀ x ((shapeList s).map Subtype.val) r
    (fun σ m' => leafNode (s.map fun e => resolve j₀ m' (σ e.1)))
    (fun b st sh w => sh = (s.map fun e => e.1.eval x) ∧ w = s.slots ∧
      st ≤ K * s.slots + 1) (by
      intro m' r' σ _ hσ
      refine ⟨true, 1, _, _, good_leaf x r' _, ?_, ?_, ?_⟩
      · rw [map_map_shape]
        apply map_congr_shape
        intro e he
        exact (hσ e.1 (List.mem_map_of_mem he)).2
      · exact slots_map_shape _ _
      · have h1 := sum_cost_le (shapeList s)
        rw [length_shapeList] at h1
        omega)
  obtain ⟨rfl, rfl, hst⟩ := hq
  exact ⟨b, st, hg, hst⟩

/-! ## Sign-test queries and their compilation -/

/-- A sign test of an expression whose compilation costs at most `K` vertices. -/
private inductive TestQ (N K : ℕ) : Type → Type where
  | test (t : SignTest) (e : Expr N) (h : e.cost ≤ K) : TestQ N K Bool

/-- The truth value of a sign test. -/
private noncomputable def testDec : SignTest → ℝ → Bool
  | .positive, a => decide (0 < a)
  | .nonneg, a => decide (0 ≤ a)
  | .zero, a => decide (a = 0)

private theorem testDec_iff (t : SignTest) (a : ℝ) : testDec t a = true ↔ t.Holds a := by
  cases t with
  | positive =>
    simp only [testDec, decide_eq_true_eq]
    exact ⟨fun h => .positive h, fun h => by cases h; assumption⟩
  | nonneg =>
    simp only [testDec, decide_eq_true_eq]
    exact ⟨fun h => .nonneg h, fun h => by cases h; assumption⟩
  | zero =>
    simp only [testDec, decide_eq_true_eq]
    exact ⟨fun h => .zero h, fun h => by cases h; assumption⟩

/-- The oracle answering every query truthfully on input `x`. -/
private noncomputable def orc {N K : ℕ} (x : Fin N → ℝ) : {ι : Type} → TestQ N K ι → ι
  | _, .test t e _ => testDec t (e.eval x)

/-- Compile a query program ending in a shape whose coordinates are expressions. -/
private noncomputable def compileF {N K KO : ℕ} (j₀ : Fin N) :
    FreeM (TestQ N K) (HalfPlaneShape {e : Expr N // e.cost ≤ KO}) → (m : ℕ) → Node N m
  | .pure s, m => compileShape j₀ s m
  | .liftBind (.test t e _) cont, m => e.compile j₀ m fun ρ m' =>
      branchNode t (resolve j₀ m' ρ) (compileF j₀ (cont true) m') (compileF j₀ (cont false) m')

private theorem compileF_spec {N K KO : ℕ} (j₀ : Fin N) (x : Fin N → ℝ)
    (p : FreeM (TestQ N K) (HalfPlaneShape {e : Expr N // e.cost ≤ KO})) :
    ∀ {m : ℕ} (r : Fin m → ℝ), ∃ b st,
      Good x r (compileF j₀ p m) b st ((p.eval (orc x)).map fun e => e.1.eval x)
        (p.eval (orc x)).slots ∧
      st ≤ (K + 1) * p.countQueries (orc x) + KO * (p.eval (orc x)).slots + 1 := by
  induction p with
  | pure s =>
    intro m r
    obtain ⟨b, st, hg, hst⟩ := compileShape_spec j₀ x s r
    exact ⟨b, st, hg, by simpa using hst⟩
  | lift_bind op cont ih =>
    intro m r
    cases op with
    | test t e he =>
    have hev : ((FreeM.lift (TestQ.test t e he)).bind cont).eval (orc x) =
        (cont (testDec t (e.eval x))).eval (orc x) := rfl
    have hcq : ((FreeM.lift (TestQ.test t e he)).bind cont).countQueries (orc x) =
        1 + (cont (testDec t (e.eval x))).countQueries (orc x) := rfl
    rw [hev, hcq]
    change ∃ b st, Good x r (e.compile j₀ m fun ρ m' => branchNode t (resolve j₀ m' ρ)
      (compileF j₀ (cont true) m') (compileF j₀ (cont false) m')) b st _ _ ∧ _
    obtain ⟨b, st, sh, w, hg, hq⟩ := e.compile_spec j₀ x r (fun ρ m' => branchNode t
        (resolve j₀ m' ρ) (compileF j₀ (cont true) m') (compileF j₀ (cont false) m'))
      (fun b st sh w => sh = ((cont (testDec t (e.eval x))).eval (orc x)).map
          (fun e => e.1.eval x) ∧ w = ((cont (testDec t (e.eval x))).eval (orc x)).slots ∧
        st ≤ (K + 1) * (1 + (cont (testDec t (e.eval x))).countQueries (orc x)) +
          KO * ((cont (testDec t (e.eval x))).eval (orc x)).slots + 1) (by
      intro m' r' ρ _ _ hρ
      have hρ' : Sum.elim x r' (resolve j₀ m' ρ) = e.eval x := hρ
      cases hdec : testDec t (e.eval x) with
      | true =>
        obtain ⟨b, st, hg, hst⟩ := ih true r'
        have ht : t.Holds (Sum.elim x r' (resolve j₀ m' ρ)) := by
          rw [hρ']; exact (testDec_iff t _).1 hdec
        refine ⟨b, st + 1, _, _, good_yes ht hg, rfl, rfl, ?_⟩
        nlinarith
      | false =>
        obtain ⟨b, st, hg, hst⟩ := ih false r'
        have ht : ¬ t.Holds (Sum.elim x r' (resolve j₀ m' ρ)) := by
          rw [hρ', ← testDec_iff, hdec]; simp
        refine ⟨b, st + 1, _, _, good_no ht hg, rfl, rfl, ?_⟩
        nlinarith)
    obtain ⟨rfl, rfl, hst⟩ := hq
    exact ⟨b, st, hg, hst⟩

/-! ## Polygon carriers -/

private theorem zero_mem_recession (R : List (ℝ × ℝ)) : (0 : ℝ × ℝ) ∈ HalfPlaneShape.recession R :=
  (PointedCone.hull ℝ {v | v ∈ R}).zero_mem

private theorem mem_recession_of_mem {R : List (ℝ × ℝ)} {v : ℝ × ℝ} (h : v ∈ R) :
    v ∈ HalfPlaneShape.recession R :=
  PointedCone.subset_hull h

private theorem add_mem_recession {R : List (ℝ × ℝ)} {u v : ℝ × ℝ}
    (hu : u ∈ HalfPlaneShape.recession R)
    (hv : v ∈ HalfPlaneShape.recession R) : u + v ∈ HalfPlaneShape.recession R :=
  (PointedCone.hull ℝ {v | v ∈ R}).add_mem hu hv

private theorem smul_mem_recession {R : List (ℝ × ℝ)} {v : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hv : v ∈ HalfPlaneShape.recession R) : t • v ∈ HalfPlaneShape.recession R :=
  (PointedCone.hull ℝ {v | v ∈ R}).smul_mem ht hv

private theorem recession_induction {R : List (ℝ × ℝ)} (p : ℝ × ℝ → Prop) (h0 : p 0)
    (hR : ∀ v ∈ R, p v) (hadd : ∀ u v, p u → p v → p (u + v))
    (hsm : ∀ (t : ℝ) u, 0 ≤ t → p u → p (t • u)) : ∀ v ∈ HalfPlaneShape.recession R, p v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hR x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsm a x a.2 hx

private theorem convex_polygon (A R : List (ℝ × ℝ)) :
    Convex ℝ (HalfPlaneShape.polygon A R).carrier := by
  change Convex ℝ (image2 (· + ·) _ _)
  rw [Set.image2_add]
  exact (convex_convexHull ℝ _).add (PointedCone.convex _)

private theorem anchor_mem_polygon {A R : List (ℝ × ℝ)} {a : ℝ × ℝ} (ha : a ∈ A) :
    a ∈ (HalfPlaneShape.polygon A R).carrier :=
  ⟨a, subset_convexHull ℝ _ ha, 0, zero_mem_recession R, add_zero a⟩

private theorem add_ray_mem_polygon {A R : List (ℝ × ℝ)} {z r : ℝ × ℝ} {t : ℝ}
    (hz : z ∈ (HalfPlaneShape.polygon A R).carrier) (hr : r ∈ R) (ht : 0 ≤ t) :
    z + t • r ∈ (HalfPlaneShape.polygon A R).carrier := by
  obtain ⟨a, ha, v, hv, rfl⟩ := hz
  refine ⟨a, ha, v + t • r, add_mem_recession hv (smul_mem_recession ht (mem_recession_of_mem hr)),
    ?_⟩
  change a + (v + t • r) = a + v + t • r
  abel

private theorem polygon_subset {A R : List (ℝ × ℝ)} {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    (hA : ∀ a ∈ A, a ∈ S) (hR : ∀ r ∈ R, ∀ s ∈ S, ∀ t : ℝ, 0 ≤ t → s + t • r ∈ S) :
    (HalfPlaneShape.polygon A R).carrier ⊆ S := by
  rintro z ⟨a, ha, v, hv, rfl⟩
  have haS : a ∈ S := convexHull_min (fun p hp => hA p hp) hS ha
  have key : ∀ v ∈ HalfPlaneShape.recession R, ∀ s ∈ S, ∀ t : ℝ, 0 ≤ t → s + t • v ∈ S := by
    apply recession_induction
    · intro s hs t _
      simpa using hs
    · exact hR
    · intro u w hu hw s hs t ht
      have := hw (s + t • u) (hu s hs t ht) t ht
      simpa [smul_add, add_assoc] using this
    · intro c u hc hu s hs t ht
      have := hu s hs (t * c) (mul_nonneg ht hc)
      simpa [smul_smul] using this
  simpa using key v hv a haS 1 zero_le_one

private theorem polygon_mono {A R A' R' : List (ℝ × ℝ)} (hA : ∀ a ∈ A, a ∈ A')
    (hR : ∀ r ∈ R, r ∈ R') :
    (HalfPlaneShape.polygon A R).carrier ⊆ (HalfPlaneShape.polygon A' R').carrier :=
  polygon_subset (convex_polygon _ _) (fun _ ha => anchor_mem_polygon (hA _ ha))
    (fun _ hr _ hs _ ht => add_ray_mem_polygon hs (hR _ hr) ht)

private theorem polygon_nil (R : List (ℝ × ℝ)) : (HalfPlaneShape.polygon [] R).carrier = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨a, ha, _, _, _⟩
  have : {p : ℝ × ℝ | p ∈ ([] : List (ℝ × ℝ))} = ∅ := by ext; simp
  rw [this, convexHull_empty] at ha
  exact ha

/-! ## Collinear data -/

/-- The Euclidean inner product on the plane. -/
private def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

private theorem sum_mul_self_pos {d : ℝ × ℝ} (hd : d ≠ 0) : 0 < d.1 * d.1 + d.2 * d.2 :=
  (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).lt_of_ne fun h =>
    hd (Prod.ext_iff.2 (mul_self_add_mul_self_eq_zero.1 h.symm))

private theorem dot_self_pos {d : ℝ × ℝ} (hd : d ≠ 0) : 0 < dot d d :=
  sum_mul_self_pos hd

private theorem eq_smul_of_cross_eq_zero {d w : ℝ × ℝ} (hd : d ≠ 0) (h : cross d w = 0) :
    w = (dot w d / dot d d) • d := by
  have hpos := dot_self_pos hd
  simp only [cross] at h
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    simp only [dot]
    linear_combination (-d.2) * h
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    simp only [dot]
    linear_combination d.1 * h

private theorem convex_ray_set (p v : ℝ × ℝ) :
    Convex ℝ {q : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ q = p + t • v} := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
  refine ⟨a * s + b * t, by positivity, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul]
  calc a • p + (a * s) • v + (b • p + (b * t) • v)
      = (a + b) • p + (a * s + b * t) • v := by rw [add_smul, add_smul]; abel
    _ = p + (a * s + b * t) • v := by rw [hab, one_smul]

private theorem convex_line_set (p v : ℝ × ℝ) : Convex ℝ {q : ℝ × ℝ | ∃ t : ℝ, q = p + t • v} := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b _ _ hab
  refine ⟨a * s + b * t, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul]
  calc a • p + (a * s) • v + (b • p + (b * t) • v)
      = (a + b) • p + (a * s + b * t) • v := by rw [add_smul, add_smul]; abel
    _ = p + (a * s + b * t) • v := by rw [hab, one_smul]

/-- A point of the line through `a0` with direction `d`, recovered from its coordinate. -/
private theorem eq_add_smul_of_cross {a0 a d : ℝ × ℝ} (hd : d ≠ 0) (h : cross d (a - a0) = 0) :
    a = a0 + (dot (a - a0) d / dot d d) • d := by
  have := eq_smul_of_cross_eq_zero hd h
  rw [← this]
  abel

private theorem polygon_eq_point {a0 : ℝ × ℝ} {As R : List (ℝ × ℝ)} (hA : ∀ a ∈ As, a - a0 = 0)
    (hR : ∀ r ∈ R, r = 0) : (HalfPlaneShape.polygon (a0 :: As) R).carrier = {a0} := by
  apply Subset.antisymm
  · refine polygon_subset (convex_singleton a0) (fun a ha => ?_) (fun r hr s hs t _ => ?_)
    · rcases List.mem_cons.1 ha with rfl | ha
      · rfl
      · exact mem_singleton_iff.2 (sub_eq_zero.1 (hA a ha))
    · rw [hR r hr, smul_zero, add_zero]
      exact hs
  · exact singleton_subset_iff.2 (anchor_mem_polygon List.mem_cons_self)

private theorem polygon_eq_segment {a0 d amin amax : ℝ × ℝ} {As R : List (ℝ × ℝ)} (hd : d ≠ 0)
    (hA : ∀ a ∈ a0 :: As, cross d (a - a0) = 0) (hR0 : ∀ r ∈ R, dot r d = 0)
    (hRc : ∀ r ∈ R, cross d r = 0) (hmin : amin ∈ a0 :: As) (hmax : amax ∈ a0 :: As)
    (hlo : ∀ a ∈ a0 :: As, dot (amin - a0) d ≤ dot (a - a0) d)
    (hhi : ∀ a ∈ a0 :: As, dot (a - a0) d ≤ dot (amax - a0) d) :
    (HalfPlaneShape.polygon (a0 :: As) R).carrier = segment ℝ amin amax := by
  have hpos := dot_self_pos hd
  apply Subset.antisymm
  · refine polygon_subset (convex_segment amin amax) (fun a ha => ?_) (fun r hr s hs t _ => ?_)
    · have ea := eq_add_smul_of_cross hd (hA a ha)
      have emin := eq_add_smul_of_cross hd (hA amin hmin)
      have emax := eq_add_smul_of_cross hd (hA amax hmax)
      set la := dot (a - a0) d
      set lmin := dot (amin - a0) d
      set lmax := dot (amax - a0) d
      have h1 : lmin ≤ la := hlo a ha
      have h2 : la ≤ lmax := hhi a ha
      rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
      · have : a = amin := by
          rw [ea, emin]
          have : la = lmin := le_antisymm (heq ▸ h2) h1
          rw [this]
        rw [this]
        exact left_mem_segment ℝ amin amax
      · refine ⟨(lmax - la) / (lmax - lmin), (la - lmin) / (lmax - lmin), ?_, ?_, ?_, ?_⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
        · field_simp
          ring
        · rw [ea, emin, emax]
          have hne : lmax - lmin ≠ 0 := by linarith
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp
            ring
    · have hr0 : r = 0 := by
        have := eq_smul_of_cross_eq_zero hd (hRc r hr)
        rw [this, hR0 r hr, zero_div, zero_smul]
      rw [hr0, smul_zero, add_zero]
      exact hs
  · exact (convex_polygon _ _).segment_subset (anchor_mem_polygon hmin) (anchor_mem_polygon hmax)

private theorem polygon_eq_ray {a0 d amin rp : ℝ × ℝ} {As R : List (ℝ × ℝ)} (hd : d ≠ 0)
    (hA : ∀ a ∈ a0 :: As, cross d (a - a0) = 0) (hRc : ∀ r ∈ R, cross d r = 0)
    (hnn : ∀ r ∈ R, 0 ≤ dot r d) (hrp : rp ∈ R) (hpos : 0 < dot rp d)
    (hmin : amin ∈ a0 :: As) (hlo : ∀ a ∈ a0 :: As, dot (amin - a0) d ≤ dot (a - a0) d) :
    (HalfPlaneShape.polygon (a0 :: As) R).carrier =
      {q : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ q = amin + t • rp} := by
  have hdd := dot_self_pos hd
  set νp := dot rp d / dot d d with hνp
  have hνp0 : 0 < νp := div_pos hpos hdd
  have erp : rp = νp • d := eq_smul_of_cross_eq_zero hd (hRc rp hrp)
  set βm := dot (amin - a0) d / dot d d with hβm
  have emin : amin = a0 + βm • d := eq_add_smul_of_cross hd (hA amin hmin)
  apply Subset.antisymm
  · refine polygon_subset (convex_ray_set amin rp) (fun a ha => ?_) (fun r hr s hs t ht => ?_)
    · set α := dot (a - a0) d / dot d d with hα
      have ea : a = a0 + α • d := eq_add_smul_of_cross hd (hA a ha)
      have hle : βm ≤ α := div_le_div_of_nonneg_right (hlo a ha) hdd.le
      refine ⟨(α - βm) / νp, div_nonneg (by linarith) hνp0.le, ?_⟩
      calc a = a0 + α • d := ea
        _ = (a0 + βm • d) + ((α - βm) / νp) • (νp • d) := by
          rw [smul_smul, add_assoc, ← add_smul]
          congr 2
          field_simp
          ring
        _ = amin + ((α - βm) / νp) • rp := by rw [← emin, ← erp]
    · obtain ⟨u, hu, rfl⟩ := hs
      set ν := dot r d / dot d d with hν
      have er : r = ν • d := eq_smul_of_cross_eq_zero hd (hRc r hr)
      have hν0 : 0 ≤ ν := div_nonneg (hnn r hr) hdd.le
      refine ⟨u + t * ν / νp, by positivity, ?_⟩
      calc amin + u • rp + t • r = amin + u • (νp • d) + t • (ν • d) := by rw [← erp, ← er]
        _ = amin + (u + t * ν / νp) • (νp • d) := by
          rw [smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
          congr 2
          field_simp
        _ = amin + (u + t * ν / νp) • rp := by rw [← erp]
  · rintro q ⟨t, ht, rfl⟩
    exact add_ray_mem_polygon (anchor_mem_polygon hmin) hrp ht

private theorem polygon_eq_line {a0 d rp rm : ℝ × ℝ} {As R : List (ℝ × ℝ)} (hd : d ≠ 0)
    (hA : ∀ a ∈ a0 :: As, cross d (a - a0) = 0) (hRc : ∀ r ∈ R, cross d r = 0)
    (hrp : rp ∈ R) (hpos : 0 < dot rp d) (hrm : rm ∈ R) (hneg : dot rm d < 0) :
    (HalfPlaneShape.polygon (a0 :: As) R).carrier = {q : ℝ × ℝ | ∃ t : ℝ, q = a0 + t • d} := by
  have hdd := dot_self_pos hd
  apply Subset.antisymm
  · refine polygon_subset (convex_line_set a0 d) (fun a ha => ?_) (fun r hr s hs t _ => ?_)
    · exact ⟨_, eq_add_smul_of_cross hd (hA a ha)⟩
    · obtain ⟨u, rfl⟩ := hs
      set ν := dot r d / dot d d with hν
      have er : r = ν • d := eq_smul_of_cross_eq_zero hd (hRc r hr)
      refine ⟨u + t * ν, ?_⟩
      calc a0 + u • d + t • r = a0 + u • d + t • (ν • d) := by rw [← er]
        _ = a0 + (u + t * ν) • d := by rw [smul_smul, add_assoc, ← add_smul]
  · rintro q ⟨t, rfl⟩
    have h0 : a0 ∈ (HalfPlaneShape.polygon (a0 :: As) R).carrier :=
      anchor_mem_polygon List.mem_cons_self
    rcases le_or_gt 0 t with ht | ht
    · set νp := dot rp d / dot d d with hνp
      have hνp0 : 0 < νp := div_pos hpos hdd
      have erp : rp = νp • d := eq_smul_of_cross_eq_zero hd (hRc rp hrp)
      have := add_ray_mem_polygon h0 hrp (t := t / νp) (div_nonneg ht hνp0.le)
      convert this using 2
      rw [erp, smul_smul, div_mul_cancel₀ t hνp0.ne']
    · set νm := dot rm d / dot d d with hνm
      have hνm0 : νm < 0 := div_neg_of_neg_of_pos hneg hdd
      have erm : rm = νm • d := eq_smul_of_cross_eq_zero hd (hRc rm hrm)
      have := add_ray_mem_polygon h0 hrm (t := t / νm) (div_nonneg_of_nonpos ht.le hνm0.le)
      convert this using 2
      rw [erm, smul_smul, div_mul_cancel₀ t hνm0.ne]

private theorem mem_span_pair_of_cross {u v : ℝ × ℝ} (h : cross u v ≠ 0) (w : ℝ × ℝ) :
    w ∈ Submodule.span ℝ ({u, v} : Set (ℝ × ℝ)) := by
  have hw : w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      simp only [cross]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      simp only [cross]
      ring
  rw [hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem interior_convexHull_triangle {p u v : ℝ × ℝ} (h : cross u v ≠ 0) :
    (interior (convexHull ℝ ({p, p + u, p + v} : Set (ℝ × ℝ)))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (ℝ × ℝ) (ℝ × ℝ)
      ⟨p, by simp⟩]
  rw [eq_top_iff]
  intro w _
  have hu : u ∈ vectorSpan ℝ ({p, p + u, p + v} : Set (ℝ × ℝ)) := by
    have := vsub_mem_vectorSpan ℝ (s := ({p, p + u, p + v} : Set (ℝ × ℝ)))
      (p₁ := p + u) (p₂ := p) (by simp) (by simp)
    simpa using this
  have hv : v ∈ vectorSpan ℝ ({p, p + u, p + v} : Set (ℝ × ℝ)) := by
    have := vsub_mem_vectorSpan ℝ (s := ({p, p + u, p + v} : Set (ℝ × ℝ)))
      (p₁ := p + v) (p₂ := p) (by simp) (by simp)
    simpa using this
  have hspan : Submodule.span ℝ ({u, v} : Set (ℝ × ℝ)) ≤
      vectorSpan ℝ ({p, p + u, p + v} : Set (ℝ × ℝ)) := by
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hv
  exact hspan (mem_span_pair_of_cross h w)

private theorem interior_polygon_nonempty {a0 u v : ℝ × ℝ} {As R : List (ℝ × ℝ)}
    (hu : u ∈ As.map (· - a0) ++ R) (hv : v ∈ As.map (· - a0) ++ R) (h : cross u v ≠ 0) :
    (interior (HalfPlaneShape.polygon (a0 :: As) R).carrier).Nonempty := by
  have h0 : a0 ∈ (HalfPlaneShape.polygon (a0 :: As) R).carrier :=
    anchor_mem_polygon List.mem_cons_self
  have hmem : ∀ w ∈ As.map (· - a0) ++ R,
      a0 + w ∈ (HalfPlaneShape.polygon (a0 :: As) R).carrier := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      have : a0 + (a - a0) = a := by abel
      rw [this]
      exact anchor_mem_polygon (List.mem_cons_of_mem _ ha)
    · simpa using add_ray_mem_polygon h0 hw zero_le_one
  have hsub : convexHull ℝ ({a0, a0 + u, a0 + v} : Set (ℝ × ℝ)) ⊆
      (HalfPlaneShape.polygon (a0 :: As) R).carrier := by
    apply convexHull_min _ (convex_polygon _ _)
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact h0
    · exact hmem u hu
    · exact hmem v hv
  exact (interior_convexHull_triangle h).mono (interior_mono hsub)

/-! ## Counting the edges of an intersection -/

private theorem boundary_eq_of_two {h g : ClosedHalfPlane} {p q : ℝ × ℝ}
    (hpq : p ≠ q)
    (hp : p ∈ h.boundary) (hq : q ∈ h.boundary) (gp : p ∈ g.boundary) (gq : q ∈ g.boundary) :
    h.boundary = g.boundary := by
  have key : ∀ {h g : ClosedHalfPlane}, p ∈ h.boundary → q ∈ h.boundary → p ∈ g.boundary →
      q ∈ g.boundary → h.boundary ⊆ g.boundary := by
    intro h g hp hq gp gq z hz
    simp only [ClosedHalfPlane.boundary, ClosedHalfPlane.value, mem_ofPred_eq] at hp hq gp gq hz ⊢
    have hn := h.normal_ne_zero
    have hcr : (q.1 - p.1) * (z.2 - p.2) - (z.1 - p.1) * (q.2 - p.2) = 0 := by
      by_cases ha : h.normal.1 = 0
      · have hb : h.normal.2 ≠ 0 := fun hb => hn (Prod.ext ha hb)
        apply mul_left_cancel₀ hb
        linear_combination (q.1 - p.1) * hz - (z.1 - p.1) * hq + (z.1 - q.1) * hp
      · apply mul_left_cancel₀ ha
        linear_combination -(q.2 - p.2) * hz + (z.2 - p.2) * hq - (z.2 - q.2) * hp
    have hv : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hpq (Prod.ext (by linarith [hc.1]) (by linarith [hc.2]))
    have e1 : (g.normal.1 * (z.1 - p.1) + g.normal.2 * (z.2 - p.2)) * (q.1 - p.1) = 0 := by
      linear_combination (z.1 - p.1) * (gq - gp) + g.normal.2 * hcr
    have e2 : (g.normal.1 * (z.1 - p.1) + g.normal.2 * (z.2 - p.2)) * (q.2 - p.2) = 0 := by
      linear_combination (z.2 - p.2) * (gq - gp) - g.normal.1 * hcr
    have e3 : g.normal.1 * (z.1 - p.1) + g.normal.2 * (z.2 - p.2) = 0 := by
      rcases hv with hv | hv
      · exact (mul_eq_zero.1 e1).resolve_right hv
      · exact (mul_eq_zero.1 e2).resolve_right hv
    linear_combination e3 + gp
  exact Subset.antisymm (key hp hq gp gq) (key gp gq hp hq)

private theorem edges_common_subset {n : ℕ} (input : Vector ClosedHalfPlane n) :
    HalfPlaneShape.edges (ClosedHalfPlane.common input) ⊆
      Set.range fun i : Fin n => ClosedHalfPlane.common input ∩ input[i].boundary := by
  rintro e ⟨h, hsub, rfl, p, hp, q, hq, hpq⟩
  set s := ClosedHalfPlane.common input
  have hval : ∀ (g : ClosedHalfPlane) (u v : ℝ × ℝ) (a b : ℝ),
      g.value (a • u + b • v) = a * g.value u + b * g.value v := by
    intro g u v a b
    simp only [ClosedHalfPlane.value, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  set m : ℝ × ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hps : p ∈ s := hp.1
  have hqs : q ∈ s := hq.1
  have hms : m ∈ s := by
    simp only [s, ClosedHalfPlane.common, mem_iInter] at hps hqs ⊢
    intro i
    have h1 := hps i
    have h2 := hqs i
    simp only [ClosedHalfPlane.carrier, mem_ofPred_eq] at h1 h2 ⊢
    rw [hval]
    linarith
  have hmb : h.value m = h.offset := by
    have h1 : h.value p = h.offset := hp.2
    have h2 : h.value q = h.offset := hq.2
    rw [hval, h1, h2]
    ring
  have htight : ∃ i : Fin n, input[i].value m = input[i].offset := by
    by_contra hno
    push Not at hno
    have hlt : ∀ i : Fin n, input[i].value m < input[i].offset := by
      intro i
      have : m ∈ input[i].carrier := by
        simp only [s, ClosedHalfPlane.common, mem_iInter] at hms
        exact hms i
      exact lt_of_le_of_ne this (hno i)
    set O : Set (ℝ × ℝ) := ⋂ i : Fin n, {z | input[i].value z < input[i].offset}
    have hO : IsOpen O := by
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt (by unfold ClosedHalfPlane.value; fun_prop) continuous_const
    have hcont : Continuous fun t : ℝ => m + t • h.normal := by fun_prop
    have hmem : (fun t : ℝ => m + t • h.normal) ⁻¹' O ∈ nhds (0 : ℝ) := by
      apply (hO.preimage hcont).mem_nhds
      simp only [mem_preimage, zero_smul, add_zero, O, mem_iInter, mem_ofPred_eq]
      exact hlt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have hin : m + (ε / 2) • h.normal ∈ O := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [sub_zero, abs_of_pos (by positivity)]
      linarith
    have hins : m + (ε / 2) • h.normal ∈ s := by
      simp only [O, mem_iInter, mem_ofPred_eq] at hin
      simp only [s, ClosedHalfPlane.common, mem_iInter]
      intro i
      exact (hin i).le
    have hle := hsub hins
    simp only [ClosedHalfPlane.carrier, mem_ofPred_eq] at hle
    have hpos : 0 < h.normal.1 * h.normal.1 + h.normal.2 * h.normal.2 :=
      sum_mul_self_pos h.normal_ne_zero
    have : h.value (m + (ε / 2) • h.normal) =
        h.value m + ε / 2 * (h.normal.1 * h.normal.1 + h.normal.2 * h.normal.2) := by
      simp only [ClosedHalfPlane.value, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [this, hmb] at hle
    have : 0 < ε / 2 * (h.normal.1 * h.normal.1 + h.normal.2 * h.normal.2) := by positivity
    linarith
  obtain ⟨i, hi⟩ := htight
  have hpi : p ∈ input[i].carrier := by
    simp only [s, ClosedHalfPlane.common, mem_iInter] at hps
    exact hps i
  have hqi : q ∈ input[i].carrier := by
    simp only [s, ClosedHalfPlane.common, mem_iInter] at hqs
    exact hqs i
  simp only [ClosedHalfPlane.carrier, mem_ofPred_eq] at hpi hqi
  rw [hval] at hi
  have hpb : p ∈ input[i].boundary := by
    change input[i].value p = input[i].offset
    linarith
  have hqb : q ∈ input[i].boundary := by
    change input[i].value q = input[i].offset
    linarith
  refine ⟨i, ?_⟩
  simp only
  rw [boundary_eq_of_two hpq hp.2 hq.2 hpb hqb]

private theorem edges_common_encard_le {n : ℕ} (input : Vector ClosedHalfPlane n) :
    (HalfPlaneShape.edges (ClosedHalfPlane.common input)).encard ≤ n := by
  calc (HalfPlaneShape.edges (ClosedHalfPlane.common input)).encard
      ≤ (Set.range fun i : Fin n => ClosedHalfPlane.common input ∩ input[i].boundary).encard :=
        Set.encard_le_encard (edges_common_subset input)
    _ ≤ (Set.univ : Set (Fin n)).encard := by
        rw [← Set.image_univ]
        exact Set.encard_image_le _ _
    _ = n := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-! ## Expression constructors -/

section Exprs

private def eadd {N : ℕ} (a b : Expr N) : Expr N := .bin .add a b
private def esub {N : ℕ} (a b : Expr N) : Expr N := .bin .sub a b
private def emul {N : ℕ} (a b : Expr N) : Expr N := .bin .mul a b
private def ediv {N : ℕ} (a b : Expr N) : Expr N := .bin .div a b
private def eneg {N : ℕ} (a : Expr N) : Expr N := .cst .sub 0 a
/-- The constant `c`, read off the input coordinate `j₀`. -/
private def econst {N : ℕ} (j₀ : Fin N) (c : ℝ) : Expr N := .cst .add c (.cst .mul 0 (.var j₀))

@[simp] private theorem eval_var {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (Expr.var j).eval x = x j := rfl
@[simp] private theorem eval_eadd {N : ℕ} (x : Fin N → ℝ) (a b : Expr N) :
    (eadd a b).eval x = a.eval x + b.eval x := rfl
@[simp] private theorem eval_esub {N : ℕ} (x : Fin N → ℝ) (a b : Expr N) :
    (esub a b).eval x = a.eval x - b.eval x := rfl
@[simp] private theorem eval_emul {N : ℕ} (x : Fin N → ℝ) (a b : Expr N) :
    (emul a b).eval x = a.eval x * b.eval x := rfl
@[simp] private theorem eval_ediv {N : ℕ} (x : Fin N → ℝ) (a b : Expr N) :
    (ediv a b).eval x = a.eval x / b.eval x := rfl
@[simp] private theorem eval_eneg {N : ℕ} (x : Fin N → ℝ) (a : Expr N) :
    (eneg a).eval x = -a.eval x := by
  simp [eneg, Expr.eval, opApp]
@[simp] private theorem eval_econst {N : ℕ} (x : Fin N → ℝ) (j₀ : Fin N) (c : ℝ) :
    (econst j₀ c).eval x = c := by
  simp [econst, Expr.eval, opApp]

@[simp] private theorem cost_var {N : ℕ} (j : Fin N) : (Expr.var j).cost = 0 := rfl
@[simp] private theorem cost_eadd {N : ℕ} (a b : Expr N) :
    (eadd a b).cost = a.cost + b.cost + 1 := rfl
@[simp] private theorem cost_esub {N : ℕ} (a b : Expr N) :
    (esub a b).cost = a.cost + b.cost + 1 := rfl
@[simp] private theorem cost_emul {N : ℕ} (a b : Expr N) :
    (emul a b).cost = a.cost + b.cost + 1 := rfl
@[simp] private theorem cost_ediv {N : ℕ} (a b : Expr N) :
    (ediv a b).cost = a.cost + b.cost + 2 := rfl
@[simp] private theorem cost_eneg {N : ℕ} (a : Expr N) : (eneg a).cost = a.cost + 1 := rfl
@[simp] private theorem cost_econst {N : ℕ} (j₀ : Fin N) (c : ℝ) : (econst j₀ c).cost = 2 := rfl

end Exprs

/-- Expressions whose compilation costs at most `K` vertices. -/
private abbrev BE (N K : ℕ) := {e : Expr N // e.cost ≤ K}

/-- A planar point with bounded coordinate expressions. -/
private abbrev BP (N K : ℕ) := BE N K × BE N K

/-- Raise the cost bound of an expression. -/
private def BE.up {N K K' : ℕ} (h : K ≤ K') (e : BE N K) : BE N K' := ⟨e.1, e.2.trans h⟩

/-- Raise the cost bound of a point. -/
private def BP.up {N K K' : ℕ} (h : K ≤ K') (p : BP N K) : BP N K' := (p.1.up h, p.2.up h)

/-- The value of a point. -/
private noncomputable def BP.ev {N K : ℕ} (x : Fin N → ℝ) (p : BP N K) : ℝ × ℝ :=
  (p.1.1.eval x, p.2.1.eval x)

@[simp] private theorem BE.up_val {N K K' : ℕ} (h : K ≤ K') (e : BE N K) : (e.up h).1 = e.1 := rfl

@[simp] private theorem BP.ev_up {N K K' : ℕ} (x : Fin N → ℝ) (h : K ≤ K') (p : BP N K) :
    (p.up h).ev x = p.ev x := rfl

/-! ## Query programs -/

/-- The bound on the cost of every tested expression. -/
private abbrev KT : ℕ := 512

/-- Query programs over `N` input coordinates. -/
private abbrev Alg (N : ℕ) (α : Type) := FreeM (TestQ N KT) α

/-- A single sign test. -/
private def ask {N : ℕ} (t : SignTest) (e : Expr N) (h : e.cost ≤ KT) : Alg N Bool :=
  FreeM.lift (.test t e h)

@[simp] private theorem eval_ask {N : ℕ} (x : Fin N → ℝ) (t : SignTest) (e : Expr N)
    (h : e.cost ≤ KT) :
    (ask t e h).eval (orc x) = testDec t (e.eval x) := rfl

@[simp] private theorem countQueries_ask {N : ℕ} (x : Fin N → ℝ) (t : SignTest) (e : Expr N)
    (h : e.cost ≤ KT) : (ask t e h).countQueries (orc x) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] private theorem testDec_positive (a : ℝ) : testDec .positive a = decide (0 < a) := rfl
@[simp] private theorem testDec_nonneg (a : ℝ) : testDec .nonneg a = decide (0 ≤ a) := rfl
@[simp] private theorem testDec_zero (a : ℝ) : testDec .zero a = decide (a = 0) := rfl

section Combinators

/-- Keep the elements accepted by a query predicate. -/
private def filterF {N : ℕ} {α : Type} (p : α → Alg N Bool) : List α → Alg N (List α)
  | [] => pure []
  | a :: l => do
      let b ← p a
      let r ← filterF p l
      pure (if b then a :: r else r)

private theorem eval_filterF {N : ℕ} {α : Type} (x : Fin N → ℝ) (p : α → Alg N Bool) (l : List α) :
    (filterF p l).eval (orc x) = l.filter fun a => (p a).eval (orc x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : (p a).eval (orc x) <;> simp [filterF, h, ih]

private theorem countQueries_filterF_le {N : ℕ} {α : Type} (x : Fin N → ℝ) (p : α → Alg N Bool)
    (c : ℕ)
    (hp : ∀ a, (p a).countQueries (orc x) ≤ c) (l : List α) :
    (filterF p l).countQueries (orc x) ≤ c * l.length := by
  induction l with
  | nil => simp [filterF]
  | cons a l ih =>
    simp only [filterF, FreeM.countQueries_bind, FreeM.countQueries_pure, List.length_cons]
    have := hp a
    nlinarith

/-- The first element accepted by a query predicate. -/
private def findF {N : ℕ} {α : Type} (p : α → Alg N Bool) : List α → Alg N (Option α)
  | [] => pure none
  | a :: l => do
      let b ← p a
      if b then pure (some a) else findF p l

private theorem eval_findF {N : ℕ} {α : Type} (x : Fin N → ℝ) (p : α → Alg N Bool) (l : List α) :
    (findF p l).eval (orc x) = l.find? fun a => (p a).eval (orc x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [findF, FreeM.eval_bind, List.find?_cons]
    cases (p a).eval (orc x)
    · simpa using ih
    · rfl

private theorem countQueries_findF_le {N : ℕ} {α : Type} (x : Fin N → ℝ) (p : α → Alg N Bool)
    (c : ℕ)
    (hp : ∀ a, (p a).countQueries (orc x) ≤ c) (l : List α) :
    (findF p l).countQueries (orc x) ≤ c * l.length := by
  induction l with
  | nil => simp [findF]
  | cons a l ih =>
    simp only [findF, FreeM.countQueries_bind, List.length_cons]
    have := hp a
    cases (p a).eval (orc x)
    · simp only [Bool.false_eq_true, ite_false]
      nlinarith
    · simp only [ite_true, FreeM.countQueries_pure]
      nlinarith

/-- Scan a list, replacing the current element whenever the query says the new one is better. -/
private def argF {N : ℕ} {α : Type} (better : α → α → Alg N Bool) : α → List α → Alg N α
  | cur, [] => pure cur
  | cur, a :: l => do
      let b ← better a cur
      argF better (if b then a else cur) l

private theorem argF_spec {N : ℕ} {α : Type} (x : Fin N → ℝ) (better : α → α → Alg N Bool)
    (key : α → ℝ)
    (hb : ∀ a c, (better a c).eval (orc x) = decide (key a < key c)) (l : List α) :
    ∀ cur : α, (argF better cur l).eval (orc x) ∈ cur :: l ∧
      ∀ a ∈ cur :: l, key ((argF better cur l).eval (orc x)) ≤ key a := by
  induction l with
  | nil =>
    intro cur
    simp [argF]
  | cons a l ih =>
    intro cur
    simp only [argF, FreeM.eval_bind, hb]
    by_cases h : key a < key cur
    · simp only [h, decide_true, ite_true]
      obtain ⟨h1, h2⟩ := ih a
      refine ⟨List.mem_cons_of_mem _ h1, fun b hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact (h2 a List.mem_cons_self).trans h.le
      · exact h2 b hb'
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := ih cur
      refine ⟨?_, fun b hb' => ?_⟩
      · rcases List.mem_cons.1 h1 with h1 | h1
        · rw [h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.1 hb' with rfl | hb'
        · exact h2 b List.mem_cons_self
        · rcases List.mem_cons.1 hb' with rfl | hb'
          · exact (h2 cur List.mem_cons_self).trans (not_lt.1 h)
          · exact h2 b (List.mem_cons_of_mem _ hb')

private theorem countQueries_argF_le {N : ℕ} {α : Type} (x : Fin N → ℝ)
    (better : α → α → Alg N Bool) (c : ℕ)
    (hp : ∀ a b, (better a b).countQueries (orc x) ≤ c) (l : List α) :
    ∀ cur : α, (argF better cur l).countQueries (orc x) ≤ c * l.length := by
  induction l with
  | nil => intro cur; simp [argF]
  | cons a l ih =>
    intro cur
    simp only [argF, FreeM.countQueries_bind, List.length_cons]
    have := hp a cur
    have := ih (if (better a cur).eval (orc x) then a else cur)
    nlinarith

/-! ### Evaluating interpreted programs -/

private theorem eval_liftM {N : ℕ} {F : Type → Type} {β : Type}
    (interp : {ι : Type} → F ι → Alg N ι)
    (p : FreeM F β) (x : Fin N → ℝ) :
    (p.liftM interp).eval (orc x) = p.eval (fun q => (interp q).eval (orc x)) :=
  congrArg Id.run ((FreeM.isMonadHom_pure_eval (orc x)).map_freeMLiftM interp p)

private theorem countQueries_liftM_le {N : ℕ} {F : Type → Type} {β : Type}
    (interp : {ι : Type} → F ι → Alg N ι)
    (p : FreeM F β) (x : Fin N → ℝ) (c : ℕ)
    (h : ∀ {ι : Type} (q : F ι), (interp q).countQueries (orc x) ≤ c) :
    (p.liftM interp).countQueries (orc x) ≤
      c * p.countQueries (fun q => (interp q).eval (orc x)) := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, FreeM.liftM_bind, FreeM.liftM_lift, FreeM.countQueries_bind,
      FreeM.countQueries_liftBind]
    have := h op
    have := ih ((interp op).eval (orc x))
    nlinarith

/-- Merge sort with a comparison given by a query program. -/
private def sortF {N : ℕ} {α : Type} (cmp : α → α → Alg N Bool) (l : List α) : Alg N (List α) :=
  (Cslib.Query.mergeSort l).liftM fun {ι} (q : Cslib.Query.LEQuery α ι) =>
    match q with
    | .le a b => cmp a b

private theorem eval_sortF {N : ℕ} {α : Type} (x : Fin N → ℝ) (cmp : α → α → Alg N Bool)
    (l : List α) :
    (sortF cmp l).eval (orc x) = l.mergeSort fun a b => (cmp a b).eval (orc x) := by
  rw [sortF, eval_liftM, Cslib.Query.eval_mergeSort]

private theorem countQueries_sortF_le {N : ℕ} {α : Type} (x : Fin N → ℝ)
    (cmp : α → α → Alg N Bool) (c : ℕ)
    (h : ∀ a b, (cmp a b).countQueries (orc x) ≤ c) (l : List α) :
    (sortF cmp l).countQueries (orc x) ≤ c * (l.length * Nat.clog 2 l.length) := by
  refine (countQueries_liftM_le _ _ x c ?_).trans ?_
  · intro ι q
    cases q with
    | le a b => exact h a b
  · exact Nat.mul_le_mul_left c (Cslib.Query.mergeSort_countQueries_le _ l)

end Combinators

/-! ### Optional bounds -/

section Bounds

/-- Every present lower bound is at most `t`. -/
private def LowOK {N K : ℕ} (x : Fin N → ℝ) (lo : Option (BE N K)) (t : ℝ) : Prop :=
  ∀ c ∈ lo, c.1.eval x ≤ t

/-- Every present upper bound is at least `t`. -/
private def HighOK {N K : ℕ} (x : Fin N → ℝ) (hi : Option (BE N K)) (t : ℝ) : Prop :=
  ∀ c ∈ hi, t ≤ c.1.eval x

@[simp] private theorem lowOK_none {N K : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    LowOK x (none : Option (BE N K)) t := by
  simp [LowOK]

@[simp] private theorem lowOK_some {N K : ℕ} (x : Fin N → ℝ) (c : BE N K) (t : ℝ) :
    LowOK x (some c) t ↔ c.1.eval x ≤ t := by
  simp [LowOK]

@[simp] private theorem highOK_none {N K : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    HighOK x (none : Option (BE N K)) t := by
  simp [HighOK]

@[simp] private theorem highOK_some {N K : ℕ} (x : Fin N → ℝ) (c : BE N K) (t : ℝ) :
    HighOK x (some c) t ↔ t ≤ c.1.eval x := by
  simp [HighOK]

private theorem ask_cost_sub {N K : ℕ} (hK : 2 * K + 1 ≤ KT) (a b : BE N K) :
    (esub a.1 b.1).cost ≤ KT := by
  have := a.2; have := b.2; simp; omega

/-- The largest present value, by sign tests. -/
private def optMaxF {N K : ℕ} (hK : 2 * K + 1 ≤ KT) : Option (BE N K) → List (Option (BE N K)) →
    Alg N (Option (BE N K))
  | cur, [] => pure cur
  | cur, none :: l => optMaxF hK cur l
  | none, some v :: l => optMaxF hK (some v) l
  | some c, some v :: l => do
      let b ← ask .positive (esub v.1 c.1) (ask_cost_sub hK v c)
      optMaxF hK (some (if b then v else c)) l

/-- The smallest present value, by sign tests. -/
private def optMinF {N K : ℕ} (hK : 2 * K + 1 ≤ KT) : Option (BE N K) → List (Option (BE N K)) →
    Alg N (Option (BE N K))
  | cur, [] => pure cur
  | cur, none :: l => optMinF hK cur l
  | none, some v :: l => optMinF hK (some v) l
  | some c, some v :: l => do
      let b ← ask .positive (esub c.1 v.1) (ask_cost_sub hK c v)
      optMinF hK (some (if b then v else c)) l

private theorem optMaxF_spec {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), ∀ t : ℝ,
      (LowOK x ((optMaxF hK cur l).eval (orc x)) t ↔
        LowOK x cur t ∧ ∀ o ∈ l, LowOK x o t) := by
  induction l with
  | nil => intro cur t; simp [optMaxF]
  | cons o l ih =>
    intro cur t
    rcases o with _ | v
    · simp only [optMaxF, ih, List.mem_cons, forall_eq_or_imp, lowOK_none, true_and]
    · rcases cur with _ | c
      · simp only [optMaxF, ih, List.mem_cons, forall_eq_or_imp, lowOK_none, true_and]
      · have hev : (optMaxF hK (some c) (some v :: l)).eval (orc x) =
            (optMaxF hK (some (if c.1.eval x < v.1.eval x then v else c)) l).eval (orc x) := by
          simp only [optMaxF, FreeM.eval_bind, eval_ask, testDec_positive, eval_esub, sub_pos]
          by_cases h : c.1.eval x < v.1.eval x <;> simp [h]
        rw [hev, ih]
        simp only [List.mem_cons, forall_eq_or_imp, lowOK_some]
        by_cases h : c.1.eval x < v.1.eval x
        · simp only [h, ↓reduceIte]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h.le.trans h1, h1, h2⟩
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · simp only [h, ↓reduceIte]
          push Not at h
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, h.trans h1, h2⟩
          · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

private theorem optMinF_spec {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), ∀ t : ℝ,
      (HighOK x ((optMinF hK cur l).eval (orc x)) t ↔
        HighOK x cur t ∧ ∀ o ∈ l, HighOK x o t) := by
  induction l with
  | nil => intro cur t; simp [optMinF]
  | cons o l ih =>
    intro cur t
    rcases o with _ | v
    · simp only [optMinF, ih, List.mem_cons, forall_eq_or_imp, highOK_none, true_and]
    · rcases cur with _ | c
      · simp only [optMinF, ih, List.mem_cons, forall_eq_or_imp, highOK_none, true_and]
      · have hev : (optMinF hK (some c) (some v :: l)).eval (orc x) =
            (optMinF hK (some (if v.1.eval x < c.1.eval x then v else c)) l).eval (orc x) := by
          simp only [optMinF, FreeM.eval_bind, eval_ask, testDec_positive, eval_esub, sub_pos]
          by_cases h : v.1.eval x < c.1.eval x <;> simp [h]
        rw [hev, ih]
        simp only [List.mem_cons, forall_eq_or_imp, highOK_some]
        by_cases h : v.1.eval x < c.1.eval x
        · simp only [h, ↓reduceIte]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1.trans h.le, h1, h2⟩
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · simp only [h, ↓reduceIte]
          push Not at h
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, h1.trans h, h2⟩
          · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

private theorem optMaxF_none {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), (optMaxF hK cur l).eval (orc x) = none ↔
      cur = none ∧ ∀ o ∈ l, o = none := by
  induction l with
  | nil => intro cur; simp [optMaxF]
  | cons o l ih =>
    intro cur
    rcases o with _ | v
    · simp [optMaxF, ih]
    · rcases cur with _ | c
      · simp [optMaxF, ih]
      · simp only [optMaxF, FreeM.eval_bind, ih]
        simp

private theorem optMinF_none {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), (optMinF hK cur l).eval (orc x) = none ↔
      cur = none ∧ ∀ o ∈ l, o = none := by
  induction l with
  | nil => intro cur; simp [optMinF]
  | cons o l ih =>
    intro cur
    rcases o with _ | v
    · simp [optMinF, ih]
    · rcases cur with _ | c
      · simp [optMinF, ih]
      · simp only [optMinF, FreeM.eval_bind, ih]
        simp

private theorem countQueries_optMaxF_le {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), (optMaxF hK cur l).countQueries (orc x) ≤ l.length := by
  induction l with
  | nil => intro cur; simp [optMaxF]
  | cons o l ih =>
    intro cur
    rcases o with _ | v
    · simp only [optMaxF, List.length_cons]; have := ih cur; omega
    · rcases cur with _ | c
      · simp only [optMaxF, List.length_cons]; have := ih (some v); omega
      · simp only [optMaxF, FreeM.countQueries_bind, countQueries_ask, List.length_cons]
        have := ih (some (if (ask .positive (esub v.1 c.1) (ask_cost_sub hK v c)).eval (orc x)
          then v else c))
        omega

private theorem countQueries_optMinF_le {N K : ℕ} (x : Fin N → ℝ) (hK : 2 * K + 1 ≤ KT)
    (l : List (Option (BE N K))) :
    ∀ cur : Option (BE N K), (optMinF hK cur l).countQueries (orc x) ≤ l.length := by
  induction l with
  | nil => intro cur; simp [optMinF]
  | cons o l ih =>
    intro cur
    rcases o with _ | v
    · simp only [optMinF, List.length_cons]; have := ih cur; omega
    · rcases cur with _ | c
      · simp only [optMinF, List.length_cons]; have := ih (some v); omega
      · simp only [optMinF, FreeM.countQueries_bind, countQueries_ask, List.length_cons]
        have := ih (some (if (ask .positive (esub c.1 v.1) (ask_cost_sub hK c v)).eval (orc x)
          then v else c))
        omega

end Bounds

/-! ## The input half-planes -/

section Input

private def ia {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.1, by omega⟩
private def ib {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.1 + 1, by omega⟩
private def ic {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.1 + 2, by omega⟩

/-- First normal coordinate of half-plane `i`. -/
private def eA {n : ℕ} (i : Fin n) : Expr (3 * n) := .var (ia i)
/-- Second normal coordinate of half-plane `i`. -/
private def eB {n : ℕ} (i : Fin n) : Expr (3 * n) := .var (ib i)
/-- Offset of half-plane `i`. -/
private def eC {n : ℕ} (i : Fin n) : Expr (3 * n) := .var (ic i)

@[simp] private theorem cost_eA {n : ℕ} (i : Fin n) : (eA i).cost = 0 := rfl
@[simp] private theorem cost_eB {n : ℕ} (i : Fin n) : (eB i).cost = 0 := rfl
@[simp] private theorem cost_eC {n : ℕ} (i : Fin n) : (eC i).cost = 0 := rfl

@[simp] private theorem eval_eA {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (eA i).eval x = x (ia i) := rfl
@[simp] private theorem eval_eB {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (eB i).eval x = x (ib i) := rfl
@[simp] private theorem eval_eC {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (eC i).eval x = x (ic i) := rfl

private theorem coordinates_ia {n : ℕ} (input : Vector ClosedHalfPlane n) (i : Fin n) :
    ClosedHalfPlane.coordinates input (ia i) = input[i].normal.1 := by
  simp only [ClosedHalfPlane.coordinates, ia]
  have h1 : 3 * i.1 / 3 = i.1 := by omega
  have h2 : 3 * i.1 % 3 = 0 := by omega
  simp only [h1, h2, ite_true]

private theorem coordinates_ib {n : ℕ} (input : Vector ClosedHalfPlane n) (i : Fin n) :
    ClosedHalfPlane.coordinates input (ib i) = input[i].normal.2 := by
  simp only [ClosedHalfPlane.coordinates, ib]
  have h1 : (3 * i.1 + 1) / 3 = i.1 := by omega
  have h2 : (3 * i.1 + 1) % 3 = 1 := by omega
  simp only [h1, h2, ite_true, one_ne_zero, ite_false]

private theorem coordinates_ic {n : ℕ} (input : Vector ClosedHalfPlane n) (i : Fin n) :
    ClosedHalfPlane.coordinates input (ic i) = input[i].offset := by
  simp only [ClosedHalfPlane.coordinates, ic]
  have h1 : (3 * i.1 + 2) / 3 = i.1 := by omega
  have h2 : (3 * i.1 + 2) % 3 = 2 := by omega
  simp only [h1, h2, ite_false, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]

end Input

/-! ## Lines of the two non-vertical families -/

/-- Cost bound of interval endpoints. -/
private abbrev KE : ℕ := 16

section Lines

/-- Slope of line `i`: `-a/b` in the upper family, `a/b` in the negated lower family. -/
private def slopeE {n : ℕ} (F : Bool) (i : Fin n) : Expr (3 * n) :=
  if F then ediv (eneg (eA i)) (eB i) else ediv (eA i) (eB i)

/-- Intercept of line `i`: `c/b` in the upper family, `-c/b` in the negated lower family. -/
private def interE {n : ℕ} (F : Bool) (i : Fin n) : Expr (3 * n) :=
  if F then ediv (eC i) (eB i) else ediv (eneg (eC i)) (eB i)

private theorem cost_slopeE {n : ℕ} (F : Bool) (i : Fin n) : (slopeE F i).cost ≤ 3 := by
  cases F <;> simp [slopeE]

private theorem cost_interE {n : ℕ} (F : Bool) (i : Fin n) : (interE F i).cost ≤ 3 := by
  cases F <;> simp [interE]

/-- The slope value. -/
private noncomputable def sl {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) : ℝ :=
  (slopeE F i).eval x

/-- The intercept value. -/
private noncomputable def it {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) : ℝ :=
  (interE F i).eval x

/-- The value of line `i` at abscissa `t`. -/
private noncomputable def lv {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  sl F x i * t + it F x i

/-- The dual point (slope, intercept) of line `i`. -/
private noncomputable def dual {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) : ℝ × ℝ :=
  (sl F x i, it F x i)

private theorem sl_true {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    sl true x i = -x (ia i) / x (ib i) := by
  simp [sl, slopeE]

private theorem it_true {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    it true x i = x (ic i) / x (ib i) := by
  simp [it, interE]

private theorem sl_false {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    sl false x i = -sl true x i := by
  simp [sl, slopeE, neg_div]

private theorem it_false {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    it false x i = -it true x i := by
  simp [it, interE, neg_div]

private theorem lv_false {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (t : ℝ) :
    lv false x i t = -lv true x i t := by
  simp only [lv, sl_false, it_false]
  ring

/-- The abscissa where lines `i` and `j` of a family meet. -/
private def brkE {n : ℕ} (F : Bool) (i j : Fin n) : Expr (3 * n) :=
  ediv (esub (interE F j) (interE F i)) (esub (slopeE F i) (slopeE F j))

private theorem cost_brkE {n : ℕ} (F : Bool) (i j : Fin n) : (brkE F i j).cost ≤ KE := by
  have := cost_slopeE F i; have := cost_slopeE F j
  have := cost_interE F i; have := cost_interE F j
  simp only [brkE, cost_ediv, cost_esub, KE]
  omega

private def brkB {n : ℕ} (F : Bool) (i j : Fin n) : BE (3 * n) KE := ⟨brkE F i j, cost_brkE F i j⟩

/-- The value of the meeting abscissa. -/
private noncomputable def brkv {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i j : Fin n) : ℝ :=
  (it F x j - it F x i) / (sl F x i - sl F x j)

@[simp] private theorem eval_brkB {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i j : Fin n) :
    (brkB F i j).1.eval x = brkv F x i j := rfl

private theorem lv_brkv {n : ℕ} {F : Bool} {x : Fin (3 * n) → ℝ} {i j : Fin n}
    (h : sl F x i ≠ sl F x j) :
    lv F x i (brkv F x i j) = lv F x j (brkv F x i j) := by
  have h' : sl F x i - sl F x j ≠ 0 := sub_ne_zero.2 h
  unfold lv brkv
  field_simp
  ring

private theorem cost_sub_slope {n : ℕ} (F : Bool) (i j : Fin n) :
    (esub (slopeE F i) (slopeE F j)).cost ≤ KT := by
  have := cost_slopeE F i; have := cost_slopeE F j; simp [KT]; omega

private theorem cost_sub_inter {n : ℕ} (F : Bool) (i j : Fin n) :
    (esub (interE F i) (interE F j)).cost ≤ KT := by
  have := cost_interE F i; have := cost_interE F j; simp [KT]; omega

@[simp] private theorem eval_slopeE {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (slopeE F i).eval x = sl F x i := rfl

@[simp] private theorem eval_interE {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (interE F i).eval x = it F x i := rfl

end Lines

/-! ## Sorting lines by slope, then intercept -/

section Sorting

/-- Compare two lines lexicographically by (slope, intercept). -/
private def lexLE {n : ℕ} (F : Bool) (i j : Fin n) : Alg (3 * n) Bool := do
  let gt ← ask .positive (esub (slopeE F j) (slopeE F i)) (cost_sub_slope F j i)
  if gt then pure true else do
    let eq ← ask .zero (esub (slopeE F j) (slopeE F i)) (cost_sub_slope F j i)
    if eq then ask .nonneg (esub (interE F j) (interE F i)) (cost_sub_inter F j i)
    else pure false

private theorem eval_lexLE {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i j : Fin n) :
    (lexLE F i j).eval (orc x) = decide (toLex (dual F x i) ≤ toLex (dual F x j)) := by
  simp only [Prod.Lex.toLex_le_toLex]
  simp only [lexLE, FreeM.eval_bind, eval_ask, testDec_positive, eval_esub, eval_slopeE, sub_pos,
    dual]
  by_cases h1 : sl F x i < sl F x j
  · simp [h1]
  · by_cases h2 : sl F x j = sl F x i
    · simp [h2]
    · have h2' : sl F x i ≠ sl F x j := fun h => h2 h.symm
      have h3 : sl F x j - sl F x i ≠ 0 := sub_ne_zero.2 h2
      simp [h1, h2', h3]

private theorem countQueries_lexLE_le {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i j : Fin n) :
    (lexLE F i j).countQueries (orc x) ≤ 3 := by
  simp only [lexLE, FreeM.countQueries_bind, countQueries_ask]
  split
  · simp
  · simp only [FreeM.countQueries_bind, countQueries_ask]
    split <;> simp

private theorem lexSorted {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (l : List (Fin n)) :
    (l.mergeSort fun a b => (lexLE F a b).eval (orc x)).Pairwise
      (fun a b => toLex (dual F x a) ≤ toLex (dual F x b)) := by
  have := List.pairwise_mergeSort (le := fun a b => (lexLE F a b).eval (orc x))
    (fun a b c hab hbc => by
      simp only [eval_lexLE, decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (fun a b => by
      simp only [eval_lexLE, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _) l
  exact this.imp fun h => by simpa [eval_lexLE] using h

end Sorting

/-! ## Keeping one line per slope -/

section Dedup

/-- Drop every line whose slope equals that of its predecessor in a sorted list. -/
private def dedupF {n : ℕ} (F : Bool) : Option (Fin n) → List (Fin n) → Alg (3 * n) (List (Fin n))
  | _, [] => pure []
  | none, i :: l => do
      let r ← dedupF F (some i) l
      pure (i :: r)
  | some p, i :: l => do
      let eq ← ask .zero (esub (slopeE F i) (slopeE F p)) (cost_sub_slope F i p)
      let r ← dedupF F (some i) l
      pure (if eq then r else i :: r)

private theorem dedupF_spec {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (l : List (Fin n)) :
    ∀ prev : Option (Fin n),
      (prev.toList ++ l).Pairwise (fun a b => toLex (dual F x a) ≤ toLex (dual F x b)) →
      let D := (dedupF F prev l).eval (orc x)
      (∀ i ∈ D, i ∈ l) ∧ D.Pairwise (fun a b => sl F x a < sl F x b) ∧
        (∀ p ∈ prev, ∀ i ∈ D, sl F x p < sl F x i) ∧
        (∀ j ∈ l, (∃ i ∈ D, sl F x i = sl F x j ∧ it F x i ≤ it F x j) ∨
          ∃ p ∈ prev, sl F x p = sl F x j ∧ it F x p ≤ it F x j) := by
  induction l with
  | nil =>
    intro prev _
    simp [dedupF]
  | cons i l ih =>
    intro prev hs
    rcases prev with _ | p
    · simp only [Option.toList_none, List.nil_append] at hs
      have hs' : ((some i).toList ++ l).Pairwise
          (fun a b => toLex (dual F x a) ≤ toLex (dual F x b)) := by simpa using hs
      obtain ⟨h1, h2, h3, h4⟩ := ih (some i) hs'
      simp only [dedupF, FreeM.eval_bind, FreeM.eval_pure]
      refine ⟨?_, ?_, by simp, ?_⟩
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 k hk)
      · exact List.Pairwise.cons (fun k hk => h3 i rfl k hk) h2
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact Or.inl ⟨j, List.mem_cons_self, rfl, le_rfl⟩
        · rcases h4 j hj with ⟨k, hk, hk'⟩ | ⟨q, hq, hq'⟩
          · exact Or.inl ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
          · have hqi : q = i := by simpa [eq_comm] using hq
            rw [hqi] at hq'
            exact Or.inl ⟨i, List.mem_cons_self, hq'⟩
    · simp only [Option.toList_some, List.singleton_append] at hs
      have hpi : toLex (dual F x p) ≤ toLex (dual F x i) :=
        List.rel_of_pairwise_cons hs List.mem_cons_self
      have hs' : ((some i).toList ++ l).Pairwise
          (fun a b => toLex (dual F x a) ≤ toLex (dual F x b)) := by
        simpa using hs.of_cons
      obtain ⟨h1, h2, h3, h4⟩ := ih (some i) hs'
      have hpi' : sl F x p < sl F x i ∨ sl F x p = sl F x i ∧ it F x p ≤ it F x i := by
        simpa [Prod.Lex.toLex_le_toLex, dual] using hpi
      simp only [dedupF, FreeM.eval_bind, eval_ask, testDec_zero, eval_esub, FreeM.eval_pure]
      by_cases heq : sl F x i = sl F x p
      · have : (slopeE F i).eval x - (slopeE F p).eval x = 0 := by
          simp only [sl] at heq; rw [heq]; ring
        simp only [this, decide_true, ↓reduceIte]
        refine ⟨fun k hk => List.mem_cons_of_mem _ (h1 k hk), h2, ?_, ?_⟩
        · intro q hq k hk
          have hqp : q = p := by simpa [eq_comm] using hq
          rw [hqp]
          have := h3 i rfl k hk
          linarith
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · refine Or.inr ⟨p, rfl, heq.symm, ?_⟩
            rcases hpi' with h | h
            · linarith
            · exact h.2
          · rcases h4 j hj with ⟨k, hk, hk'⟩ | ⟨q, hq, hq'⟩
            · exact Or.inl ⟨k, hk, hk'⟩
            · have hqi : q = i := by simpa [eq_comm] using hq
              rw [hqi] at hq'
              refine Or.inr ⟨p, rfl, heq.symm.trans hq'.1, ?_⟩
              rcases hpi' with h | h
              · linarith
              · exact h.2.trans hq'.2
      · have : (slopeE F i).eval x - (slopeE F p).eval x ≠ 0 := by
          intro h; apply heq; simp only [sl]; linarith
        simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt : sl F x p < sl F x i := by
          rcases hpi' with h | h
          · exact h
          · exact absurd h.1.symm heq
        refine ⟨?_, List.Pairwise.cons (fun k hk => h3 i rfl k hk) h2, ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h1 k hk)
        · intro q hq k hk
          have hqp : q = p := by simpa [eq_comm] using hq
          rw [hqp]
          rcases List.mem_cons.1 hk with rfl | hk
          · exact hlt
          · exact hlt.trans (h3 i rfl k hk)
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact Or.inl ⟨j, List.mem_cons_self, rfl, le_rfl⟩
          · rcases h4 j hj with ⟨k, hk, hk'⟩ | ⟨q, hq, hq'⟩
            · exact Or.inl ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
            · have hqi : q = i := by simpa [eq_comm] using hq
              rw [hqi] at hq'
              exact Or.inl ⟨i, List.mem_cons_self, hq'⟩

private theorem dedupF_ne_nil {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (i : Fin n)
    (l : List (Fin n)) :
    (dedupF F none (i :: l)).eval (orc x) ≠ [] := by
  simp [dedupF]

private theorem dedupF_length_le {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (l : List (Fin n)) :
    ∀ prev : Option (Fin n), ((dedupF F prev l).eval (orc x)).length ≤ l.length := by
  induction l with
  | nil => intro prev; simp [dedupF]
  | cons i l ih =>
    intro prev
    rcases prev with _ | p
    · simp only [dedupF, FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
      have := ih (some i); omega
    · simp only [dedupF, FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
      have := ih (some i)
      split <;> simp <;> omega

private theorem countQueries_dedupF_le {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (l : List (Fin n)) :
    ∀ prev : Option (Fin n), (dedupF F prev l).countQueries (orc x) ≤ l.length := by
  induction l with
  | nil => intro prev; simp [dedupF]
  | cons i l ih =>
    intro prev
    rcases prev with _ | p
    · simp only [dedupF, FreeM.countQueries_bind, FreeM.countQueries_pure, List.length_cons]
      have := ih (some i); omega
    · simp only [dedupF, FreeM.countQueries_bind, countQueries_ask, FreeM.countQueries_pure,
        List.length_cons]
      have := ih (some i); omega

end Dedup

/-! ## The lower-hull scan in the dual -/

section Scan

/-- The orientation of the dual points of `b`, `a`, `p`. -/
private def crossE {n : ℕ} (F : Bool) (a b p : Fin n) : Expr (3 * n) :=
  esub (emul (esub (slopeE F a) (slopeE F b)) (esub (interE F p) (interE F b)))
    (emul (esub (slopeE F p) (slopeE F b)) (esub (interE F a) (interE F b)))

private theorem cost_crossE {n : ℕ} (F : Bool) (a b p : Fin n) : (crossE F a b p).cost ≤ KT := by
  have := cost_slopeE F a; have := cost_slopeE F b; have := cost_slopeE F p
  have := cost_interE F a; have := cost_interE F b; have := cost_interE F p
  simp only [crossE, cost_esub, cost_emul, KT]
  omega

private theorem eval_crossE {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (a b p : Fin n) :
    (crossE F a b p).eval x = cross (dual F x a - dual F x b) (dual F x p - dual F x b) := by
  simp [crossE, cross, dual]

/-- Pop the stack while its top two lines do not make a strict left turn with `p`. -/
private def popF {n : ℕ} (F : Bool) (p : Fin n) : List (Fin n) → Alg (3 * n) (List (Fin n))
  | a :: b :: rest => do
      let pos ← ask .positive (crossE F a b p) (cost_crossE F a b p)
      if pos then pure (a :: b :: rest) else popF F p (b :: rest)
  | st => pure st

/-- The monotone-chain scan of the dual points. -/
private def scanF {n : ℕ} (F : Bool) : List (Fin n) → List (Fin n) → Alg (3 * n) (List (Fin n))
  | st, [] => pure st
  | st, p :: ps => do
      let st' ← popF F p st
      scanF F (p :: st') ps

private theorem popF_mirror {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (p : Fin n)
    (st : List (Fin n)) :
    ((popF F p st).eval (orc x)).map (dual F x) =
        (popNonLeft (dual F x p) (st.map (dual F x))).ret ∧
      (popF F p st).countQueries (orc x) =
        (popNonLeft (dual F x p) (st.map (dual F x))).time := by
  induction st with
  | nil => simp [popF, popNonLeft]
  | cons a tl ih =>
    rcases tl with _ | ⟨b, rest⟩
    · simp [popF, popNonLeft]
    · simp only [popF, List.map_cons, popNonLeft, FreeM.eval_bind, FreeM.countQueries_bind,
        eval_ask, countQueries_ask, testDec_positive, eval_crossE, ret_bind, time_bind,
        time_tick]
      by_cases hc : cross (dual F x a - dual F x b) (dual F x p - dual F x b) ≤ 0
      · have hc' : ¬ 0 < cross (dual F x a - dual F x b) (dual F x p - dual F x b) := not_lt.2 hc
        simp only [hc, hc', decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [List.map_cons] at ih
        exact ⟨ih.1, by rw [ih.2]⟩
      · have hc' : 0 < cross (dual F x a - dual F x b) (dual F x p - dual F x b) := not_le.1 hc
        simp [hc, hc']

private theorem scanF_mirror {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (ps : List (Fin n)) :
    ∀ st : List (Fin n), ((scanF F st ps).eval (orc x)).map (dual F x) =
        (chainScan (st.map (dual F x)) (ps.map (dual F x))).ret ∧
      (scanF F st ps).countQueries (orc x) =
        (chainScan (st.map (dual F x)) (ps.map (dual F x))).time := by
  induction ps with
  | nil => intro st; simp [scanF, chainScan]
  | cons p ps ih =>
    intro st
    obtain ⟨h1, h2⟩ := popF_mirror F x p st
    obtain ⟨h3, h4⟩ := ih (p :: (popF F p st).eval (orc x))
    simp only [List.map_cons, h1] at h3 h4
    simp only [scanF, List.map_cons, chainScan, FreeM.eval_bind, FreeM.countQueries_bind,
      ret_bind, time_bind]
    exact ⟨h3, by rw [h2, h4]⟩

private theorem popF_subset {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (p : Fin n)
    (st : List (Fin n)) :
    ∀ i ∈ (popF F p st).eval (orc x), i ∈ st := by
  induction st with
  | nil => simp [popF]
  | cons a tl ih =>
    rcases tl with _ | ⟨b, rest⟩
    · simp [popF]
    · intro i hi
      simp only [popF, FreeM.eval_bind] at hi
      split at hi
      · exact hi
      · exact List.mem_cons_of_mem _ (ih i hi)

private theorem scanF_subset {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (ps : List (Fin n)) :
    ∀ st : List (Fin n), ∀ i ∈ (scanF F st ps).eval (orc x), i ∈ st ∨ i ∈ ps := by
  induction ps with
  | nil => intro st i hi; exact Or.inl (by simpa [scanF] using hi)
  | cons p ps ih =>
    intro st i hi
    simp only [scanF, FreeM.eval_bind] at hi
    rcases ih _ i hi with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (popF_subset F x p st i h)
    · exact Or.inr (List.mem_cons_of_mem _ h)

end Scan

/-! ## Pieces of an envelope -/

/-- A line of a family active on the interval between two optional abscissae. -/
private structure Piece (n : ℕ) where
  line : Option (Fin n)
  lo : Option (BE (3 * n) KE)
  hi : Option (BE (3 * n) KE)

section Pieces

/-- Consecutive envelope lines and the breakpoints between them. -/
private def mkPieces {n : ℕ} (F : Bool) : Option (BE (3 * n) KE) → List (Fin n) → List (Piece n)
  | lo, [] => [⟨none, lo, none⟩]
  | lo, [d] => [⟨some d, lo, none⟩]
  | lo, d :: d' :: ds =>
      ⟨some d, lo, some (brkB F d d')⟩ :: mkPieces F (some (brkB F d d')) (d' :: ds)

/-- Pieces that end in an unbounded piece, each ending where the next begins. -/
private def WC {n : ℕ} : List (Piece n) → Prop
  | [] => False
  | [p] => p.hi = none
  | p :: q :: l => p.hi = q.lo ∧ WC (q :: l)

private theorem mkPieces_WC {n : ℕ} (F : Bool) (st : List (Fin n)) :
    ∀ lo : Option (BE (3 * n) KE), WC (mkPieces F lo st) := by
  induction st with
  | nil => intro lo; simp [mkPieces, WC]
  | cons d tl ih =>
    intro lo
    rcases tl with _ | ⟨d', ds⟩
    · simp [mkPieces, WC]
    · have := ih (some (brkB F d d'))
      rcases ds with _ | ⟨d'', ds⟩
      · simp only [mkPieces] at this ⊢
        exact ⟨rfl, this⟩
      · simp only [mkPieces] at this ⊢
        exact ⟨rfl, this⟩

private theorem mkPieces_head {n : ℕ} (F : Bool) (st : List (Fin n)) (lo : Option (BE (3 * n) KE)) :
    ∀ p ∈ (mkPieces F lo st).head?, p.lo = lo := by
  rcases st with _ | ⟨d, _ | ⟨d', ds⟩⟩ <;> simp [mkPieces]

private theorem length_mkPieces {n : ℕ} (F : Bool) (st : List (Fin n)) :
    ∀ lo : Option (BE (3 * n) KE), (mkPieces F lo st).length ≤ st.length + 1 := by
  induction st with
  | nil => intro lo; simp [mkPieces]
  | cons d tl ih =>
    intro lo
    rcases tl with _ | ⟨d', ds⟩
    · simp [mkPieces]
    · have := ih (some (brkB F d d'))
      simp only [mkPieces, List.length_cons] at this ⊢
      omega

/-- The envelope property of a piece. -/
private def PieceOK {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (items : List (Fin n)) (pc : Piece n) :
    Prop :=
  match pc.line with
  | none => items = []
  | some d => d ∈ items ∧
      (∀ t, LowOK x pc.lo t → HighOK x pc.hi t → ∀ j ∈ items, lv F x d t ≤ lv F x j t) ∧
      (pc.hi = none → ∀ j ∈ items, sl F x d ≤ sl F x j) ∧
      (pc.lo = none → ∀ j ∈ items, sl F x j ≤ sl F x d)

private theorem affine_nonneg_between {α β lo hi t : ℝ} (h1 : 0 ≤ α * lo + β) (h2 : 0 ≤ α * hi + β)
    (hl : lo ≤ t) (hh : t ≤ hi) : 0 ≤ α * t + β := by
  rcases le_total 0 α with ha | ha
  · nlinarith
  · nlinarith

private theorem pairwise_slope_inj {n : ℕ} {F : Bool} {x : Fin (3 * n) → ℝ} {l : List (Fin n)}
    (h : l.Pairwise fun a b => sl F x a < sl F x b) {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l)
    (hab : sl F x a = sl F x b) : a = b :=
  List.inj_on_of_nodup_map (List.pairwise_map.2 h).nodup ha hb hab

/-- Conditions on the left end of a piece. -/
private def LeftOK {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (dd : List (Fin n))
    (lo : Option (BE (3 * n) KE))
    (d : Fin n) : Prop :=
  (lo = none → ∀ s ∈ dd, sl F x s ≤ sl F x d) ∧
    ∀ c ∈ lo, ∀ s ∈ dd, lv F x d (c.1.eval x) ≤ lv F x s (c.1.eval x)

private theorem mkPieces_ok {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (items dd : List (Fin n))
    (hdom : ∀ j ∈ items, ∃ s ∈ dd, sl F x s = sl F x j ∧ it F x s ≤ it F x j)
    (hdd : ∀ s ∈ dd, s ∈ items) (hinj : dd.Pairwise fun a b => sl F x a < sl F x b) :
    ∀ (st : List (Fin n)) (lo : Option (BE (3 * n) KE)), (∀ d ∈ st, d ∈ dd) →
      st.IsChain (fun a b => sl F x b < sl F x a) →
      (∀ s ∈ dd, st.IsChain fun a b => 0 ≤ cross (dual F x a - dual F x b)
        (dual F x s - dual F x b)) →
      (∀ d ∈ st.getLast?, ∀ s ∈ dd, sl F x d ≤ sl F x s) →
      (∀ d ∈ st.head?, LeftOK F x dd lo d) → (st = [] → items = []) →
      ∀ pc ∈ mkPieces F lo st, PieceOK F x items pc := by
  -- from domination by `dd` to all items
  have lift : ∀ (d : Fin n) (t : ℝ), (∀ s ∈ dd, lv F x d t ≤ lv F x s t) →
      ∀ j ∈ items, lv F x d t ≤ lv F x j t := by
    intro d t h j hj
    obtain ⟨s, hs, hsl, hit⟩ := hdom j hj
    have := h s hs
    unfold lv at this ⊢
    rw [hsl] at this
    linarith
  have liftsl : ∀ (d : Fin n), (∀ s ∈ dd, sl F x d ≤ sl F x s) →
      ∀ j ∈ items, sl F x d ≤ sl F x j := by
    intro d h j hj
    obtain ⟨s, hs, hsl, _⟩ := hdom j hj
    rw [← hsl]; exact h s hs
  have liftsl' : ∀ (d : Fin n), (∀ s ∈ dd, sl F x s ≤ sl F x d) →
      ∀ j ∈ items, sl F x j ≤ sl F x d := by
    intro d h j hj
    obtain ⟨s, hs, hsl, _⟩ := hdom j hj
    rw [← hsl]; exact h s hs
  -- the pair condition at a breakpoint
  have pairv : ∀ a b : Fin n, sl F x b < sl F x a → ∀ s : Fin n,
      0 ≤ cross (dual F x a - dual F x b) (dual F x s - dual F x b) →
      lv F x b (brkv F x a b) ≤ lv F x s (brkv F x a b) := by
    intro a b hab s hc
    have hpos : 0 < sl F x a - sl F x b := by linarith
    simp only [cross, dual, Prod.fst_sub, Prod.snd_sub] at hc
    have key : (sl F x a - sl F x b) * (lv F x s (brkv F x a b) - lv F x b (brkv F x a b)) =
        (sl F x a - sl F x b) * (it F x s - it F x b) -
          (sl F x s - sl F x b) * (it F x a - it F x b) := by
      unfold lv brkv
      field_simp
      ring
    have : 0 ≤ (sl F x a - sl F x b) * (lv F x s (brkv F x a b) - lv F x b (brkv F x a b)) := by
      rw [key]; linarith
    have := (mul_nonneg_iff_of_pos_left hpos).1 this
    linarith
  intro st
  induction st with
  | nil =>
    intro lo _ _ _ _ _ hnil pc hpc
    simp only [mkPieces, List.mem_singleton] at hpc
    subst hpc
    exact hnil rfl
  | cons d tl ih =>
    intro lo hmem hch hcr hlast hhead _ pc hpc
    have hdmem : d ∈ dd := hmem d List.mem_cons_self
    have hleft : LeftOK F x dd lo d := hhead d rfl
    rcases tl with _ | ⟨d', ds⟩
    · -- the last piece
      simp only [mkPieces, List.mem_singleton] at hpc
      subst hpc
      have hmin : ∀ s ∈ dd, sl F x d ≤ sl F x s := hlast d rfl
      refine ⟨hdd d hdmem, ?_, fun _ => liftsl d hmin, fun hlo => liftsl' d (hleft.1 hlo)⟩
      intro t hlo _
      apply lift
      intro s hs
      have hs1 := hmin s hs
      rcases hlot : lo with _ | c
      · have hs2 := hleft.1 hlot s hs
        have heq : s = d := pairwise_slope_inj hinj hs hdmem (le_antisymm hs2 hs1)
        rw [heq]
      · have hc := hleft.2 c (by rw [hlot]; rfl) s hs
        rw [hlot] at hlo
        simp only [lowOK_some] at hlo
        unfold lv at hc ⊢
        nlinarith
    · simp only [mkPieces, List.mem_cons] at hpc
      have hch' := List.isChain_cons_cons.1 hch
      have hdd' : sl F x d' < sl F x d := hch'.1
      have hbrk : ∀ s ∈ dd, lv F x d (brkv F x d d') ≤ lv F x s (brkv F x d d') := by
        intro s hs
        have h1 := pairv d d' hdd' s (List.isChain_cons_cons.1 (hcr s hs)).1
        rw [← lv_brkv (ne_of_gt hdd')] at h1
        exact h1
      rcases hpc with rfl | hpc
      · refine ⟨hdd d hdmem, ?_, fun h => absurd h (by simp),
          fun hlo => liftsl' d (hleft.1 hlo)⟩
        intro t hlo hhi
        apply lift
        intro s hs
        simp only [highOK_some, eval_brkB] at hhi
        have hb := hbrk s hs
        rcases hlot : lo with _ | c
        · have hs2 := hleft.1 hlot s hs
          unfold lv at hb ⊢
          nlinarith
        · have hc := hleft.2 c (by rw [hlot]; rfl) s hs
          rw [hlot] at hlo
          simp only [lowOK_some] at hlo
          have := affine_nonneg_between (α := sl F x s - sl F x d) (β := it F x s - it F x d)
            (by unfold lv at hc; linarith) (by unfold lv at hb; linarith) hlo hhi
          unfold lv
          linarith
      · refine ih (some (brkB F d d')) (fun e he => hmem e (List.mem_cons_of_mem _ he))
          hch'.2 (fun s hs => (List.isChain_cons_cons.1 (hcr s hs)).2)
          (fun e he => hlast e (by simpa using he)) ?_ (by simp) pc hpc
        intro e he
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        refine ⟨by simp, ?_⟩
        intro c hc s hs
        simp only [Option.mem_def, Option.some.injEq] at hc
        subst hc
        simp only [eval_brkB]
        rw [← lv_brkv (ne_of_gt hdd')]
        exact hbrk s hs

end Pieces

/-! ## The envelope of a family -/

section Envelope

/-- Lower envelope of the lines `items`: sort, keep one line per slope, scan, and cut. -/
private def envelopeF {n : ℕ} (F : Bool) (items : List (Fin n)) : Alg (3 * n) (List (Piece n)) := do
  let srt ← sortF (lexLE F) items
  let dd ← dedupF F none srt
  let st ← scanF F [] dd
  pure (mkPieces F none st)

private theorem envelopeF_spec {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (items : List (Fin n)) :
    WC ((envelopeF F items).eval (orc x)) ∧
      (∀ p ∈ ((envelopeF F items).eval (orc x)).head?, p.lo = none) ∧
      ∀ pc ∈ (envelopeF F items).eval (orc x), PieceOK F x items pc := by
  set srt := items.mergeSort fun a b => (lexLE F a b).eval (orc x) with hsrt
  have hperm : srt.Perm items := List.mergeSort_perm _ _
  have hsorted := lexSorted F x items
  rw [← hsrt] at hsorted
  set dd := (dedupF F none srt).eval (orc x) with hdd
  obtain ⟨d1, d2, _, d4⟩ := dedupF_spec F x srt none (by simpa using hsorted)
  rw [← hdd] at d1 d2 d4
  set st := (scanF F [] dd).eval (orc x) with hst
  set ps := dd.map (dual F x) with hps
  have hps_sorted : ps.Pairwise fun a b => toLex a < toLex b := by
    rw [hps, List.pairwise_map]
    exact d2.imp fun h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hmir := (scanF_mirror F x dd []).1
  rw [← hst] at hmir
  simp only [List.map_nil] at hmir
  have hhull : (lowerHull ps).ret = (st.map (dual F x)).reverse := by
    simp only [lowerHull, ret_bind, ret_pure, hps, ← hmir]
  have heval : (envelopeF F items).eval (orc x) = mkPieces F none st := by
    simp only [envelopeF, FreeM.eval_bind, eval_sortF, FreeM.eval_pure, hst, hdd, hsrt]
  rw [heval]
  refine ⟨mkPieces_WC F st none, mkPieces_head F st none, ?_⟩
  have hstdd : ∀ d ∈ st, d ∈ dd := by
    intro d hd
    rcases scanF_subset F x dd [] d hd with h | h
    · simp at h
    · exact h
  apply mkPieces_ok F x items dd ?_ ?_ d2 st none hstdd ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rcases d4 j (hperm.symm.subset hj) with h | ⟨p, hp, _⟩
    · exact h
    · simp at hp
  · intro s hs
    exact hperm.subset (d1 s hs)
  · -- slopes strictly decrease along the stack
    have hsub := lowerHull_sublist ps hps_sorted
    rw [hhull] at hsub
    have hp1 : ps.Pairwise fun a b => a.1 < b.1 := by
      rw [hps, List.pairwise_map]; exact d2
    have := hp1.sublist hsub
    rw [List.pairwise_reverse, List.pairwise_map] at this
    exact this.isChain
  · intro s hs
    have := lowerHull_left_of_edges ps hps_sorted (s := dual F x s) (by
      rw [hps]; exact List.mem_map_of_mem hs)
    rw [hhull, List.isChain_reverse, List.isChain_map] at this
    exact this
  · intro d hd s hs
    have := lowerHull_head? ps hps_sorted
    rw [hhull, List.head?_reverse, List.getLast?_map, hd, hps, List.head?_map] at this
    rcases hdh : dd.head? with _ | d0
    · rw [hdh] at this; simp at this
    · rw [hdh] at this
      simp only [Option.map_some, Option.some.injEq] at this
      have hsl : sl F x d = sl F x d0 := congrArg Prod.fst this
      rw [hsl]
      rcases dd with _ | ⟨e, dd'⟩
      · simp at hdh
      · simp only [List.head?_cons, Option.some.injEq] at hdh
        subst hdh
        rcases List.mem_cons.1 hs with rfl | hs
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons d2 hs).le
  · intro d hd
    simp only [Option.mem_def] at hd
    refine ⟨fun _ s hs => ?_, by simp⟩
    have := lowerHull_getLast? ps hps_sorted
    rw [hhull, List.getLast?_reverse, List.head?_map, hd, hps, List.getLast?_map] at this
    rcases hdl : dd.getLast? with _ | dl
    · rw [hdl] at this; simp at this
    · rw [hdl] at this
      simp only [Option.map_some, Option.some.injEq] at this
      have hsl : sl F x d = sl F x dl := congrArg Prod.fst this
      rw [hsl]
      have hdl' : dl ∈ dd := List.mem_of_getLast? hdl
      rcases eq_or_ne s dl with rfl | hne
      · exact le_rfl
      · have hlast := List.getLast?_eq_some_iff.1 hdl
        obtain ⟨l1, hl1⟩ := hlast
        have hs' : s ∈ l1 := by
          rw [hl1, List.mem_append, List.mem_singleton] at hs
          exact hs.resolve_right hne
        rw [hl1] at d2
        exact (List.pairwise_append.1 d2).2.2 s hs' dl (List.mem_singleton_self dl) |>.le
  · intro hst0
    have := lowerHull_head? ps hps_sorted
    rw [hhull, hst0] at this
    simp only [List.map_nil, List.reverse_nil, List.head?_nil] at this
    have hps0 : ps = [] := List.head?_eq_none_iff.1 this.symm
    rw [hps, List.map_eq_nil_iff] at hps0
    rcases hsrt0 : srt with _ | ⟨i, l⟩
    · exact List.Perm.eq_nil (hsrt0 ▸ hperm.symm)
    · exfalso
      rw [hdd, hsrt0] at hps0
      exact dedupF_ne_nil F x i l hps0

private theorem countQueries_envelopeF_le {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ)
    (items : List (Fin n)) :
    (envelopeF F items).countQueries (orc x) ≤
      3 * (items.length * Nat.clog 2 items.length) + 3 * items.length := by
  set srt := items.mergeSort fun a b => (lexLE F a b).eval (orc x) with hsrt
  have hlen : srt.length = items.length := List.length_mergeSort _
  have h1 := countQueries_sortF_le x (lexLE F) 3 (countQueries_lexLE_le F x) items
  have h2 := countQueries_dedupF_le F x srt none
  set dd := (dedupF F none srt).eval (orc x) with hdd
  have hdlen : dd.length ≤ srt.length := dedupF_length_le F x srt none
  have h3 := (scanF_mirror F x dd []).2
  have h4 := lowerHull_time_le (dd.map (dual F x))
  simp only [lowerHull, time_bind, time_pure, add_zero] at h4
  simp only [List.map_nil] at h3
  simp only [envelopeF, FreeM.countQueries_bind, eval_sortF, FreeM.countQueries_pure]
  rw [← hsrt, ← hdd, h3]
  simp only [List.length_map] at h4
  omega

end Envelope

/-! ## Sweeping the two envelopes -/

section Walk

private theorem cost_sub_KE {n : ℕ} (a b : BE (3 * n) KE) : (esub a.1 b.1).cost ≤ KT := by
  have := a.2; have := b.2; simp [KT, KE] at *; omega

/-- Compare two optional right ends; `none` stands for `+∞`. -/
private def leO {n : ℕ} : Option (BE (3 * n) KE) → Option (BE (3 * n) KE) → Alg (3 * n) Bool
  | _, none => pure true
  | none, some _ => pure false
  | some a, some b => ask .nonneg (esub b.1 a.1) (cost_sub_KE b a)

private theorem leO_spec {n : ℕ} (x : Fin (3 * n) → ℝ) (a b : Option (BE (3 * n) KE)) :
    ((leO a b).eval (orc x) = true → ∀ t, HighOK x a t → HighOK x b t) ∧
      ((leO a b).eval (orc x) = false → ∀ t, HighOK x b t → HighOK x a t) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [leO]
  · simp [leO]
  · simp [leO]
  · simp only [leO, eval_ask, testDec_nonneg, eval_esub, sub_nonneg, decide_eq_true_eq,
      decide_eq_false_iff_not, not_le, highOK_some]
    exact ⟨fun h t ht => ht.trans h, fun h t ht => ht.trans h.le⟩

private theorem countQueries_leO_le {n : ℕ} (x : Fin (3 * n) → ℝ) (a b : Option (BE (3 * n) KE)) :
    (leO a b).countQueries (orc x) ≤ 1 := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [leO]

private theorem lowOK_of_not_highOK {n : ℕ} {x : Fin (3 * n) → ℝ} {o : Option (BE (3 * n) KE)}
    {t : ℝ}
    (h : ¬ HighOK x o t) : LowOK x o t := by
  rcases o with _ | c
  · simp at h
  · simp only [highOK_some, not_le] at h
    simpa using h.le

/-- Pairs of pieces met while sweeping both envelopes from left to right. -/
private def walk {n : ℕ} : List (Piece n) → List (Piece n) → Alg (3 * n) (List (Piece n × Piece n))
  | [p], [q] => pure [(p, q)]
  | [p], q :: q' :: qs => do
      let r ← walk [p] (q' :: qs)
      pure ((p, q) :: r)
  | p :: p' :: ps, [q] => do
      let r ← walk (p' :: ps) [q]
      pure ((p, q) :: r)
  | p :: p' :: ps, q :: q' :: qs => do
      let b ← leO p.hi q.hi
      if b then do
        let r ← walk (p' :: ps) (q :: q' :: qs)
        pure ((p, q) :: r)
      else do
        let r ← walk (p :: p' :: ps) (q' :: qs)
        pure ((p, q) :: r)
  | _, _ => pure []
termination_by P L => P.length + L.length

/-- A point lies in the closed interval of a piece. -/
private def InPiece {n : ℕ} (x : Fin (3 * n) → ℝ) (pc : Piece n) (t : ℝ) : Prop :=
  LowOK x pc.lo t ∧ HighOK x pc.hi t

private theorem walk_spec {n : ℕ} (x : Fin (3 * n) → ℝ) : ∀ (k : ℕ) (P L : List (Piece n)),
    P.length + L.length ≤ k →
    (∀ c ∈ (walk P L).eval (orc x), c.1 ∈ P ∧ c.2 ∈ L) ∧
    ((walk P L).eval (orc x)).length ≤ P.length + L.length ∧
    (walk P L).countQueries (orc x) ≤ P.length + L.length ∧
    (WC P → WC L → ∀ t : ℝ, (∀ p ∈ P.head?, LowOK x p.lo t) → (∀ q ∈ L.head?, LowOK x q.lo t) →
      ∃ c ∈ (walk P L).eval (orc x), InPiece x c.1 t ∧ InPiece x c.2 t) := by
  intro k
  induction k with
  | zero =>
    intro P L hk
    have hP : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hP
    simp [walk, WC]
  | succ k ih =>
    intro P L hk
    rcases P with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rcases L with _ | ⟨q, _ | ⟨q', qs⟩⟩
    · simp [walk, WC]
    · simp [walk, WC]
    · simp [walk, WC]
    · simp [walk, WC]
    · -- [p], [q]
      refine ⟨by simp [walk], by simp [walk], by simp [walk], ?_⟩
      intro hP hL t hp hq
      simp only [WC] at hP hL
      refine ⟨(p, q), by simp [walk], ⟨hp p rfl, by simp [hP]⟩, ⟨hq q rfl, by simp [hL]⟩⟩
    · -- [p], q :: q' :: qs
      obtain ⟨i1, i2, i3, i4⟩ := ih [p] (q' :: qs) (by simp at hk ⊢; omega)
      have hev : (walk [p] (q :: q' :: qs)).eval (orc x) =
          (p, q) :: (walk [p] (q' :: qs)).eval (orc x) := by
        simp [walk]
      have hcq : (walk [p] (q :: q' :: qs)).countQueries (orc x) =
          (walk [p] (q' :: qs)).countQueries (orc x) := by
        simp [walk]
      rw [hev, hcq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · simp
        · obtain ⟨h1, h2⟩ := i1 c hc
          exact ⟨h1, List.mem_cons_of_mem _ h2⟩
      · simp only [List.length_cons] at i2 ⊢; omega
      · simp only [List.length_cons] at i3 ⊢; omega
      · intro hP hL t hp hq
        simp only [WC] at hP hL
        by_cases hh : HighOK x q.hi t
        · exact ⟨(p, q), List.mem_cons_self, ⟨hp p rfl, by simp [hP]⟩, ⟨hq q rfl, hh⟩⟩
        · have hlo : LowOK x q'.lo t := by rw [← hL.1]; exact lowOK_of_not_highOK hh
          obtain ⟨c, hc, hc'⟩ := i4 (by simpa [WC] using hP) hL.2 t hp (by simpa using hlo)
          exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
    · simp [walk, WC]
    · -- p :: p' :: ps, [q]
      obtain ⟨i1, i2, i3, i4⟩ := ih (p' :: ps) [q] (by simp at hk ⊢; omega)
      have hev : (walk (p :: p' :: ps) [q]).eval (orc x) =
          (p, q) :: (walk (p' :: ps) [q]).eval (orc x) := by
        simp [walk]
      have hcq : (walk (p :: p' :: ps) [q]).countQueries (orc x) =
          (walk (p' :: ps) [q]).countQueries (orc x) := by
        simp [walk]
      rw [hev, hcq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · simp
        · obtain ⟨h1, h2⟩ := i1 c hc
          exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · simp only [List.length_cons] at i2 ⊢; omega
      · simp only [List.length_cons] at i3 ⊢; omega
      · intro hP hL t hp hq
        simp only [WC] at hP hL
        by_cases hh : HighOK x p.hi t
        · exact ⟨(p, q), List.mem_cons_self, ⟨hp p rfl, hh⟩, ⟨hq q rfl, by simp [hL]⟩⟩
        · have hlo : LowOK x p'.lo t := by rw [← hP.1]; exact lowOK_of_not_highOK hh
          obtain ⟨c, hc, hc'⟩ := i4 hP.2 (by simpa [WC] using hL) t (by simpa using hlo) hq
          exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
    · -- p :: p' :: ps, q :: q' :: qs
      obtain ⟨j1, j2, j3, j4⟩ := ih (p' :: ps) (q :: q' :: qs) (by simp at hk ⊢; omega)
      obtain ⟨k1, k2, k3, k4⟩ := ih (p :: p' :: ps) (q' :: qs) (by simp at hk ⊢; omega)
      have hleo := leO_spec x p.hi q.hi
      cases hb : (leO p.hi q.hi).eval (orc x) with
      | true =>
        have hev : (walk (p :: p' :: ps) (q :: q' :: qs)).eval (orc x) =
            (p, q) :: (walk (p' :: ps) (q :: q' :: qs)).eval (orc x) := by
          simp [walk, hb]
        have hcq : (walk (p :: p' :: ps) (q :: q' :: qs)).countQueries (orc x) ≤
            1 + (walk (p' :: ps) (q :: q' :: qs)).countQueries (orc x) := by
          simp only [walk, FreeM.countQueries_bind, hb, ↓reduceIte, FreeM.countQueries_pure]
          have := countQueries_leO_le x p.hi q.hi
          omega
        rw [hev]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · simp
          · obtain ⟨h1, h2⟩ := j1 c hc
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · simp only [List.length_cons] at j2 ⊢; omega
        · simp only [List.length_cons] at j3 ⊢; omega
        · intro hP hL t hp hq
          simp only [WC] at hP
          by_cases hh : HighOK x p.hi t
          · exact ⟨(p, q), List.mem_cons_self, ⟨hp p rfl, hh⟩,
              ⟨hq q rfl, hleo.1 hb t hh⟩⟩
          · have hlo : LowOK x p'.lo t := by rw [← hP.1]; exact lowOK_of_not_highOK hh
            obtain ⟨c, hc, hc'⟩ := j4 hP.2 hL t (by simpa using hlo) hq
            exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
      | false =>
        have hev : (walk (p :: p' :: ps) (q :: q' :: qs)).eval (orc x) =
            (p, q) :: (walk (p :: p' :: ps) (q' :: qs)).eval (orc x) := by
          simp [walk, hb]
        have hcq : (walk (p :: p' :: ps) (q :: q' :: qs)).countQueries (orc x) ≤
            1 + (walk (p :: p' :: ps) (q' :: qs)).countQueries (orc x) := by
          simp only [walk, FreeM.countQueries_bind, hb, Bool.false_eq_true, ↓reduceIte,
            FreeM.countQueries_pure]
          have := countQueries_leO_le x p.hi q.hi
          omega
        rw [hev]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · simp
          · obtain ⟨h1, h2⟩ := k1 c hc
            exact ⟨h1, List.mem_cons_of_mem _ h2⟩
        · simp only [List.length_cons] at k2 ⊢; omega
        · simp only [List.length_cons] at k3 ⊢; omega
        · intro hP hL t hp hq
          simp only [WC] at hL
          by_cases hh : HighOK x q.hi t
          · exact ⟨(p, q), List.mem_cons_self, ⟨hp p rfl, hleo.2 hb t hh⟩,
              ⟨hq q rfl, hh⟩⟩
          · have hlo : LowOK x q'.lo t := by rw [← hL.1]; exact lowOK_of_not_highOK hh
            obtain ⟨c, hc, hc'⟩ := k4 hP hL.2 t hp (by simpa using hlo)
            exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩

end Walk

/-! ## The cells of the sweep -/

/-- Cost bound of the coordinates of anchors and rays. -/
private abbrev KP : ℕ := 24

private theorem two_KE_le : 2 * KE + 1 ≤ KT := by norm_num [KE, KT]

section Cells

/-! ### The crossing of the active upper and lower lines -/

/-- The bound on abscissae where the upper line `e` is not below the lower line `f`: a lower
bound, an upper bound, and whether the set is nonempty when the lines are parallel. -/
private def crossF {n : ℕ} : Option (Fin n) → Option (Fin n) →
    Alg (3 * n) (Option (BE (3 * n) KE) × Option (BE (3 * n) KE) × Bool)
  | some e, some f => do
      let gt ← ask .positive (esub (slopeE true e) (slopeE true f)) (cost_sub_slope true e f)
      if gt then pure (some (brkB true e f), none, true) else do
        let z ← ask .zero (esub (slopeE true e) (slopeE true f)) (cost_sub_slope true e f)
        if z then do
          let ok ← ask .nonneg (esub (interE true e) (interE true f)) (cost_sub_inter true e f)
          pure (none, none, ok)
        else pure (none, some (brkB true e f), true)
  | _, _ => pure (none, none, true)

private theorem eval_crossF_some {n : ℕ} (x : Fin (3 * n) → ℝ) (e f : Fin n) :
    (crossF (some e) (some f)).eval (orc x) =
      if 0 < sl true x e - sl true x f then (some (brkB true e f), none, true)
      else if sl true x e - sl true x f = 0 then
        (none, none, decide (0 ≤ it true x e - it true x f))
      else (none, some (brkB true e f), true) := by
  simp only [crossF, FreeM.eval_bind, eval_ask, testDec_positive, eval_esub, eval_slopeE]
  by_cases h1 : 0 < sl true x e - sl true x f
  · simp [h1]
  · by_cases h2 : sl true x e - sl true x f = 0
    · simp [h2]
    · simp [h1, h2]

private theorem crossF_spec {n : ℕ} (x : Fin (3 * n) → ℝ) (e f : Option (Fin n)) :
    (∀ e' ∈ e, ∀ f' ∈ f, ∀ t, (lv true x f' t ≤ lv true x e' t ↔
      LowOK x ((crossF e f).eval (orc x)).1 t ∧ HighOK x ((crossF e f).eval (orc x)).2.1 t ∧
        ((crossF e f).eval (orc x)).2.2 = true)) ∧
    (∀ e' ∈ e, ∀ f' ∈ f, ((crossF e f).eval (orc x)).2.1 = none →
      sl true x f' ≤ sl true x e') ∧
    (∀ e' ∈ e, ∀ f' ∈ f, ((crossF e f).eval (orc x)).1 = none →
      sl true x e' ≤ sl true x f') ∧
    (e = none ∨ f = none → (crossF e f).eval (orc x) = (none, none, true)) := by
  rcases e with _ | e
  · simp [crossF]
  rcases f with _ | f
  · simp [crossF]
  refine ⟨?_, ?_, ?_, by simp⟩
  · intro e' he' f' hf' t
    simp only [Option.mem_def, Option.some.injEq] at he' hf'
    subst he' hf'
    have key : lv true x f t ≤ lv true x e t ↔
        0 ≤ (sl true x e - sl true x f) * t + (it true x e - it true x f) := by
      unfold lv; constructor <;> intro h <;> linarith
    rw [key, eval_crossF_some]
    rcases lt_trichotomy 0 (sl true x e - sl true x f) with hd | hd | hd
    · simp only [hd, ↓reduceIte, lowOK_some, eval_brkB, highOK_none, and_true]
      unfold brkv
      rw [div_le_iff₀ hd]
      constructor <;> intro h <;> linarith
    · have hd' : ¬ 0 < sl true x e - sl true x f := by rw [← hd]; exact lt_irrefl 0
      simp only [← hd, lt_self_iff_false, ↓reduceIte, lowOK_none, highOK_none, true_and,
        zero_mul, zero_add, decide_eq_true_eq]
    · have hd' : ¬ 0 < sl true x e - sl true x f := not_lt.2 hd.le
      have hd'' : sl true x e - sl true x f ≠ 0 := hd.ne
      simp only [hd', ↓reduceIte, hd'', lowOK_none, highOK_some, eval_brkB, true_and, and_true]
      unfold brkv
      rw [le_div_iff_of_neg hd]
      constructor <;> intro h <;> linarith
  · intro e' he' f' hf' h
    simp only [Option.mem_def, Option.some.injEq] at he' hf'
    subst he' hf'
    rw [eval_crossF_some] at h
    by_contra hlt
    push Not at hlt
    have hd : sl true x e - sl true x f < 0 := by linarith
    have hd' : ¬ 0 < sl true x e - sl true x f := not_lt.2 hd.le
    have hd'' : sl true x e - sl true x f ≠ 0 := hd.ne
    simp [hd', hd''] at h
  · intro e' he' f' hf' h
    simp only [Option.mem_def, Option.some.injEq] at he' hf'
    subst he' hf'
    rw [eval_crossF_some] at h
    by_contra hlt
    push Not at hlt
    have hd : 0 < sl true x e - sl true x f := by linarith
    simp [hd] at h

private theorem countQueries_crossF_le {n : ℕ} (x : Fin (3 * n) → ℝ) (e f : Option (Fin n)) :
    (crossF e f).countQueries (orc x) ≤ 3 := by
  rcases e with _ | e <;> rcases f with _ | f <;> simp only [crossF, FreeM.countQueries_pure,
    zero_le]
  simp only [FreeM.countQueries_bind, countQueries_ask]
  split
  · simp
  · simp only [FreeM.countQueries_bind, countQueries_ask]
    split <;> simp

/-- Whether the clipped interval is nonempty. -/
private def nonemptyF {n : ℕ} : Option (BE (3 * n) KE) → Option (BE (3 * n) KE) → Alg (3 * n) Bool
  | some l, some h => ask .nonneg (esub h.1 l.1) (cost_sub_KE h l)
  | _, _ => pure true

private theorem nonemptyF_spec {n : ℕ} (x : Fin (3 * n) → ℝ) (L H : Option (BE (3 * n) KE)) :
    (nonemptyF L H).eval (orc x) = true ↔ ∀ l ∈ L, ∀ h ∈ H, l.1.eval x ≤ h.1.eval x := by
  rcases L with _ | l <;> rcases H with _ | h <;> simp [nonemptyF]

private theorem countQueries_nonemptyF_le {n : ℕ} (x : Fin (3 * n) → ℝ)
    (L H : Option (BE (3 * n) KE)) :
    (nonemptyF L H).countQueries (orc x) ≤ 1 := by
  rcases L with _ | l <;> rcases H with _ | h <;> simp [nonemptyF]

/-! ### Anchors and rays of a cell -/

/-- Slope of a boundary function: an upper-family line, or the zero function. -/
private def slopeO {n : ℕ} (j₀ : Fin (3 * n)) : Option (Fin n) → Expr (3 * n)
  | some i => slopeE true i
  | none => econst j₀ 0

/-- Intercept of a boundary function. -/
private def interO {n : ℕ} (j₀ : Fin (3 * n)) : Option (Fin n) → Expr (3 * n)
  | some i => interE true i
  | none => econst j₀ 0

private theorem cost_slopeO {n : ℕ} (j₀ : Fin (3 * n)) (φ : Option (Fin n)) :
    (slopeO j₀ φ).cost ≤ 3 := by
  rcases φ with _ | i
  · simp [slopeO]
  · exact cost_slopeE true i

private theorem cost_interO {n : ℕ} (j₀ : Fin (3 * n)) (φ : Option (Fin n)) :
    (interO j₀ φ).cost ≤ 3 := by
  rcases φ with _ | i
  · simp [interO]
  · exact cost_interE true i

/-- Value of the slope of a boundary function. -/
private noncomputable def phS {n : ℕ} (x : Fin (3 * n) → ℝ) : Option (Fin n) → ℝ
  | some i => sl true x i
  | none => 0

/-- Value of the intercept of a boundary function. -/
private noncomputable def phT {n : ℕ} (x : Fin (3 * n) → ℝ) : Option (Fin n) → ℝ
  | some i => it true x i
  | none => 0

@[simp] private theorem eval_slopeO {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (φ : Option (Fin n)) :
    (slopeO j₀ φ).eval x = phS x φ := by
  rcases φ with _ | i <;> simp [slopeO, phS]

@[simp] private theorem eval_interO {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (φ : Option (Fin n)) :
    (interO j₀ φ).eval x = phT x φ := by
  rcases φ with _ | i <;> simp [interO, phT]

/-- The boundary functions of a cell: its lines, or the zero function if it has none. -/
private def bfuns {n : ℕ} : Option (Fin n) → Option (Fin n) → List (Option (Fin n))
  | some e, some f => [some e, some f]
  | some e, none => [some e]
  | none, some f => [some f]
  | none, none => [none]

private def zeroKE {n : ℕ} (j₀ : Fin (3 * n)) : BE (3 * n) KE := ⟨econst j₀ 0, by simp [KE]⟩

/-- The finite ends of the clipped interval, or the abscissa `0` if it has none. -/
private def basePts {n : ℕ} (j₀ : Fin (3 * n)) : Option (BE (3 * n) KE) → Option (BE (3 * n) KE) →
    List (BE (3 * n) KE)
  | some l, some h => [l, h]
  | some l, none => [l]
  | none, some h => [h]
  | none, none => [zeroKE j₀]

/-- The point of a boundary function above an abscissa. -/
private def ptOn {n : ℕ} (j₀ : Fin (3 * n)) (φ : Option (Fin n)) (w : BE (3 * n) KE) :
    BP (3 * n) KP :=
  (w.up (by norm_num [KE, KP]), ⟨eadd (emul (slopeO j₀ φ) w.1) (interO j₀ φ), by
    have := cost_slopeO j₀ φ; have := cost_interO j₀ φ; have := w.2
    simp only [cost_eadd, cost_emul, KP, KE] at *; omega⟩)

/-- A constant vector. -/
private def vecB {n : ℕ} (j₀ : Fin (3 * n)) (a b : ℝ) : BP (3 * n) KP :=
  (⟨econst j₀ a, by simp [KP]⟩, ⟨econst j₀ b, by simp [KP]⟩)

/-- The direction of a boundary function towards `+∞`. -/
private def rightRay {n : ℕ} (j₀ : Fin (3 * n)) (φ : Option (Fin n)) : BP (3 * n) KP :=
  (⟨econst j₀ 1, by simp [KP]⟩, ⟨slopeO j₀ φ, by have := cost_slopeO j₀ φ; simp [KP]; omega⟩)

/-- The direction of a boundary function towards `-∞`. -/
private def leftRay {n : ℕ} (j₀ : Fin (3 * n)) (φ : Option (Fin n)) : BP (3 * n) KP :=
  (⟨econst j₀ (-1), by simp [KP]⟩,
    ⟨eneg (slopeO j₀ φ), by have := cost_slopeO j₀ φ; simp [KP]; omega⟩)

@[simp] private theorem ev_ptOn {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (φ : Option (Fin n))
    (w : BE (3 * n) KE) :
    (ptOn j₀ φ w).ev x = (w.1.eval x, phS x φ * w.1.eval x + phT x φ) := by
  simp [ptOn, BP.ev]

@[simp] private theorem ev_vecB {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ) (a b : ℝ) :
    (vecB j₀ a b).ev x = (a, b) := by
  simp [vecB, BP.ev]

@[simp] private theorem ev_rightRay {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (φ : Option (Fin n)) :
    (rightRay j₀ φ).ev x = (1, phS x φ) := by
  simp [rightRay, BP.ev]

@[simp] private theorem ev_leftRay {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (φ : Option (Fin n)) :
    (leftRay j₀ φ).ev x = (-1, -phS x φ) := by
  simp [leftRay, BP.ev]

/-- Anchors and rays of a cell with lines `e`, `f` and clipped interval from `L` to `H`. -/
private def cellOut {n : ℕ} (j₀ : Fin (3 * n)) (e f : Option (Fin n))
    (L H : Option (BE (3 * n) KE)) :
    List (BP (3 * n) KP) × List (BP (3 * n) KP) :=
  ((basePts j₀ L H).flatMap fun w => (bfuns e f).map fun φ => ptOn j₀ φ w,
    (if e.isNone then [vecB j₀ 0 1] else []) ++ (if f.isNone then [vecB j₀ 0 (-1)] else []) ++
      (bfuns e f).flatMap fun φ =>
        (if L.isNone then [leftRay j₀ φ] else []) ++ (if H.isNone then [rightRay j₀ φ] else []))

/-- The local computation of one cell. -/
private def localF {n : ℕ} (j₀ : Fin (3 * n)) (xlo xhi : Option (BE (3 * n) KE))
    (c : Piece n × Piece n) :
    Alg (3 * n) (List (BP (3 * n) KP) × List (BP (3 * n) KP)) := do
  let r ← crossF c.1.line c.2.line
  let L ← optMaxF two_KE_le none [c.1.lo, c.2.lo, xlo, r.1]
  let H ← optMinF two_KE_le none [c.1.hi, c.2.hi, xhi, r.2.1]
  let ne ← nonemptyF L H
  pure (if r.2.2 && ne then cellOut j₀ c.1.line c.2.line L H else ([], []))

/-- The anchors and rays of all cells. -/
private def cellsF {n : ℕ} (j₀ : Fin (3 * n)) (xlo xhi : Option (BE (3 * n) KE)) :
    List (Piece n × Piece n) → Alg (3 * n) (List (BP (3 * n) KP) × List (BP (3 * n) KP))
  | [] => pure ([], [])
  | c :: cs => do
      let a ← localF j₀ xlo xhi c
      let b ← cellsF j₀ xlo xhi cs
      pure (a.1 ++ b.1, a.2 ++ b.2)

private theorem cellsF_mem {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (xlo xhi : Option (BE (3 * n) KE))
    (cs : List (Piece n × Piece n)) :
    (∀ a ∈ ((cellsF j₀ xlo xhi cs).eval (orc x)).1,
      ∃ c ∈ cs, a ∈ ((localF j₀ xlo xhi c).eval (orc x)).1) ∧
    (∀ r ∈ ((cellsF j₀ xlo xhi cs).eval (orc x)).2,
      ∃ c ∈ cs, r ∈ ((localF j₀ xlo xhi c).eval (orc x)).2) ∧
    (∀ c ∈ cs, ∀ a ∈ ((localF j₀ xlo xhi c).eval (orc x)).1,
      a ∈ ((cellsF j₀ xlo xhi cs).eval (orc x)).1) ∧
    (∀ c ∈ cs, ∀ r ∈ ((localF j₀ xlo xhi c).eval (orc x)).2,
      r ∈ ((cellsF j₀ xlo xhi cs).eval (orc x)).2) := by
  induction cs with
  | nil => simp [cellsF]
  | cons c cs ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [cellsF, FreeM.eval_bind, FreeM.eval_pure, List.mem_append, List.mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a (ha | ha)
      · exact ⟨c, Or.inl rfl, ha⟩
      · obtain ⟨c', hc', ha'⟩ := i1 a ha
        exact ⟨c', Or.inr hc', ha'⟩
    · rintro r (hr | hr)
      · exact ⟨c, Or.inl rfl, hr⟩
      · obtain ⟨c', hc', hr'⟩ := i2 r hr
        exact ⟨c', Or.inr hc', hr'⟩
    · rintro c' (rfl | hc') a ha
      · exact Or.inl ha
      · exact Or.inr (i3 c' hc' a ha)
    · rintro c' (rfl | hc') r hr
      · exact Or.inl hr
      · exact Or.inr (i4 c' hc' r hr)

private theorem length_cellOut {n : ℕ} (j₀ : Fin (3 * n)) (e f : Option (Fin n))
    (L H : Option (BE (3 * n) KE)) :
    (cellOut j₀ e f L H).1.length + (cellOut j₀ e f L H).2.length ≤ 10 := by
  rcases e with _ | e <;> rcases f with _ | f <;> rcases L with _ | l <;> rcases H with _ | h <;>
    simp [cellOut, bfuns, basePts]

private theorem length_localF {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (xlo xhi : Option (BE (3 * n) KE))
    (c : Piece n × Piece n) :
    ((localF j₀ xlo xhi c).eval (orc x)).1.length +
      ((localF j₀ xlo xhi c).eval (orc x)).2.length ≤ 10 := by
  simp only [localF, FreeM.eval_bind, FreeM.eval_pure]
  split
  · exact length_cellOut _ _ _ _ _
  · simp

private theorem countQueries_localF_le {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (xlo xhi : Option (BE (3 * n) KE)) (c : Piece n × Piece n) :
    (localF j₀ xlo xhi c).countQueries (orc x) ≤ 12 := by
  simp only [localF, FreeM.countQueries_bind, FreeM.countQueries_pure]
  have h1 := countQueries_crossF_le x c.1.line c.2.line
  have h2 := countQueries_optMaxF_le x two_KE_le [c.1.lo, c.2.lo, xlo,
    ((crossF c.1.line c.2.line).eval (orc x)).1] none
  have h3 := countQueries_optMinF_le x two_KE_le [c.1.hi, c.2.hi, xhi,
    ((crossF c.1.line c.2.line).eval (orc x)).2.1] none
  have h4 := countQueries_nonemptyF_le x
    ((optMaxF two_KE_le none [c.1.lo, c.2.lo, xlo,
      ((crossF c.1.line c.2.line).eval (orc x)).1]).eval (orc x))
    ((optMinF two_KE_le none [c.1.hi, c.2.hi, xhi,
      ((crossF c.1.line c.2.line).eval (orc x)).2.1]).eval (orc x))
  simp only [List.length_cons, List.length_nil] at h2 h3
  omega

private theorem cellsF_length {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (xlo xhi : Option (BE (3 * n) KE))
    (cs : List (Piece n × Piece n)) :
    ((cellsF j₀ xlo xhi cs).eval (orc x)).1.length +
      ((cellsF j₀ xlo xhi cs).eval (orc x)).2.length ≤ 10 * cs.length ∧
    (cellsF j₀ xlo xhi cs).countQueries (orc x) ≤ 12 * cs.length := by
  induction cs with
  | nil => simp [cellsF]
  | cons c cs ih =>
    have h1 := length_localF j₀ x xlo xhi c
    have h2 := countQueries_localF_le j₀ x xlo xhi c
    simp only [cellsF, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      FreeM.countQueries_pure, List.length_append, List.length_cons]
    omega

end Cells

/-! ## Correctness of the cells -/

section Correct

/-- The common intersection, read from the input coordinates. -/
private def commonX {n : ℕ} (x : Fin (3 * n) → ℝ) : Set (ℝ × ℝ) :=
  {z | ∀ i : Fin n, x (ia i) * z.1 + x (ib i) * z.2 ≤ x (ic i)}

/-- Facts about the classification of the input and the vertical bounds. -/
private structure Ctx {n : ℕ} (x : Fin (3 * n) → ℝ) (us ls vp vm : List (Fin n))
    (xlo xhi : Option (BE (3 * n) KE)) : Prop where
  hus : ∀ i, i ∈ us ↔ 0 < x (ib i)
  hls : ∀ i, i ∈ ls ↔ x (ib i) < 0
  hvp : ∀ i, i ∈ vp ↔ x (ib i) = 0 ∧ 0 < x (ia i)
  hvm : ∀ i, i ∈ vm ↔ x (ib i) = 0 ∧ x (ia i) < 0
  hnd : ∀ i, ¬ (x (ia i) = 0 ∧ x (ib i) = 0)
  hxlo : ∀ t, LowOK x xlo t ↔ ∀ i ∈ vm, x (ic i) / x (ia i) ≤ t
  hxhi : ∀ t, HighOK x xhi t ↔ ∀ i ∈ vp, t ≤ x (ic i) / x (ia i)
  hxlo0 : xlo = none → vm = []
  hxhi0 : xhi = none → vp = []

private theorem convex_commonX {n : ℕ} (x : Fin (3 * n) → ℝ) : Convex ℝ (commonX x) := by
  intro z hz w hw a b ha hb hab i
  have h1 := hz i
  have h2 := hw i
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : x (ia i) * (a * z.1 + b * w.1) + x (ib i) * (a * z.2 + b * w.2) =
      a * (x (ia i) * z.1 + x (ib i) * z.2) + b * (x (ia i) * w.1 + x (ib i) * w.2) := by ring
  rw [this]
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hb
  have e3 : a * x (ic i) + b * x (ic i) = x (ic i) := by rw [← add_mul, hab, one_mul]
  linarith

private theorem rec_commonX {n : ℕ} (x : Fin (3 * n) → ℝ) (r : ℝ × ℝ)
    (hr : ∀ i : Fin n, x (ia i) * r.1 + x (ib i) * r.2 ≤ 0) :
    ∀ s ∈ commonX x, ∀ t : ℝ, 0 ≤ t → s + t • r ∈ commonX x := by
  intro s hs t ht i
  have h1 := hs i
  have h2 := hr i
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : x (ia i) * (s.1 + t * r.1) + x (ib i) * (s.2 + t * r.2) =
      (x (ia i) * s.1 + x (ib i) * s.2) + t * (x (ia i) * r.1 + x (ib i) * r.2) := by ring
  rw [this]
  nlinarith

private theorem cons_U {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : 0 < x (ib i)) (t y : ℝ) :
    x (ia i) * t + x (ib i) * y ≤ x (ic i) ↔ y ≤ lv true x i t := by
  have hb' := hb.ne'
  have : lv true x i t = (x (ic i) - x (ia i) * t) / x (ib i) := by
    simp only [lv, sl_true, it_true]; field_simp; ring
  rw [this, le_div_iff₀ hb]
  constructor <;> intro h <;> linarith

private theorem cons_L {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : x (ib i) < 0) (t y : ℝ) :
    x (ia i) * t + x (ib i) * y ≤ x (ic i) ↔ lv true x i t ≤ y := by
  have hb' := hb.ne
  have : lv true x i t = (x (ic i) - x (ia i) * t) / x (ib i) := by
    simp only [lv, sl_true, it_true]; field_simp; ring
  rw [this, div_le_iff_of_neg hb]
  constructor <;> intro h <;> linarith

private theorem cons_Vp {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : x (ib i) = 0)
    (ha : 0 < x (ia i))
    (t y : ℝ) : x (ia i) * t + x (ib i) * y ≤ x (ic i) ↔ t ≤ x (ic i) / x (ia i) := by
  rw [hb, zero_mul, add_zero, le_div_iff₀ ha, mul_comm]

private theorem cons_Vm {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : x (ib i) = 0)
    (ha : x (ia i) < 0)
    (t y : ℝ) : x (ia i) * t + x (ib i) * y ≤ x (ic i) ↔ x (ic i) / x (ia i) ≤ t := by
  rw [hb, zero_mul, add_zero, div_le_iff_of_neg ha, mul_comm]

private theorem classify {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (i : Fin n) :
    i ∈ us ∨ i ∈ ls ∨ i ∈ vp ∨ i ∈ vm := by
  rcases lt_trichotomy 0 (x (ib i)) with hb | hb | hb
  · exact Or.inl ((ctx.hus i).2 hb)
  · have ha : x (ia i) ≠ 0 := fun ha => ctx.hnd i ⟨ha, hb.symm⟩
    rcases lt_or_gt_of_ne ha with ha | ha
    · exact Or.inr (Or.inr (Or.inr ((ctx.hvm i).2 ⟨hb.symm, ha⟩)))
    · exact Or.inr (Or.inr (Or.inl ((ctx.hvp i).2 ⟨hb.symm, ha⟩)))
  · exact Or.inr (Or.inl ((ctx.hls i).2 hb))

private theorem mem_commonX_iff {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (z : ℝ × ℝ) :
    z ∈ commonX x ↔ (∀ i ∈ us, z.2 ≤ lv true x i z.1) ∧ (∀ i ∈ ls, lv true x i z.1 ≤ z.2) ∧
      LowOK x xlo z.1 ∧ HighOK x xhi z.1 := by
  rw [ctx.hxlo, ctx.hxhi]
  constructor
  · intro hz
    refine ⟨fun i hi => (cons_U x i ((ctx.hus i).1 hi) _ _).1 (hz i),
      fun i hi => (cons_L x i ((ctx.hls i).1 hi) _ _).1 (hz i),
      fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨hb, ha⟩ := (ctx.hvm i).1 hi
      exact (cons_Vm x i hb ha _ _).1 (hz i)
    · obtain ⟨hb, ha⟩ := (ctx.hvp i).1 hi
      exact (cons_Vp x i hb ha _ _).1 (hz i)
  · rintro ⟨hU, hL, hlo, hhi⟩ i
    rcases classify ctx i with hi | hi | hi | hi
    · exact (cons_U x i ((ctx.hus i).1 hi) _ _).2 (hU i hi)
    · exact (cons_L x i ((ctx.hls i).1 hi) _ _).2 (hL i hi)
    · obtain ⟨hb, ha⟩ := (ctx.hvp i).1 hi
      exact (cons_Vp x i hb ha _ _).2 (hhi i hi)
    · obtain ⟨hb, ha⟩ := (ctx.hvm i).1 hi
      exact (cons_Vm x i hb ha _ _).2 (hlo i hi)

/-! ### Directions -/

private theorem dirU_right {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : 0 < x (ib i)) (σ : ℝ) :
    x (ia i) * 1 + x (ib i) * σ ≤ 0 ↔ σ ≤ sl true x i := by
  rw [sl_true, le_div_iff₀ hb]
  constructor <;> intro h <;> linarith

private theorem dirU_left {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : 0 < x (ib i)) (σ : ℝ) :
    x (ia i) * (-1) + x (ib i) * (-σ) ≤ 0 ↔ sl true x i ≤ σ := by
  rw [sl_true, div_le_iff₀ hb]
  constructor <;> intro h <;> linarith

private theorem dirL_right {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : x (ib i) < 0) (σ : ℝ) :
    x (ia i) * 1 + x (ib i) * σ ≤ 0 ↔ sl true x i ≤ σ := by
  rw [sl_true, div_le_iff_of_neg hb]
  constructor <;> intro h <;> linarith

private theorem dirL_left {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (hb : x (ib i) < 0) (σ : ℝ) :
    x (ia i) * (-1) + x (ib i) * (-σ) ≤ 0 ↔ σ ≤ sl true x i := by
  rw [sl_true, le_div_iff_of_neg hb]
  constructor <;> intro h <;> linarith

/-! ### Membership through a chain and a vertical combination -/

private theorem chain_mem {n : ℕ} {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (j₀ : Fin (3 * n))
    (x : Fin (3 * n) → ℝ)
    (L H : Option (BE (3 * n) KE)) (σ τ : ℝ)
    (hbase : ∀ w ∈ basePts j₀ L H, (w.1.eval x, σ * w.1.eval x + τ) ∈ K)
    (hleft : L = none → ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((-1 : ℝ), -σ) ∈ K)
    (hright : H = none → ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((1 : ℝ), σ) ∈ K)
    (t : ℝ) (hL : LowOK x L t) (hH : HighOK x H t) : (t, σ * t + τ) ∈ K := by
  rcases L with _ | l <;> rcases H with _ | h
  · have h0 := hbase (zeroKE j₀) (by simp [basePts])
    simp only [zeroKE, eval_econst, mul_zero, zero_add] at h0
    rcases le_or_gt 0 t with ht | ht
    · have := hright rfl _ h0 t ht
      convert this using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    · have := hleft rfl _ h0 (-t) (by linarith)
      convert this using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  · have h0 := hbase h (by simp [basePts])
    simp only [highOK_some] at hH
    have := hleft rfl _ h0 (h.1.eval x - t) (by linarith)
    convert this using 1
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  · have h0 := hbase l (by simp [basePts])
    simp only [lowOK_some] at hL
    have := hright rfl _ h0 (t - l.1.eval x) (by linarith)
    convert this using 1
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  · have hl := hbase l (by simp [basePts])
    have hh := hbase h (by simp [basePts])
    simp only [lowOK_some] at hL
    simp only [highOK_some] at hH
    set vl := l.1.eval x
    set vh := h.1.eval x
    rcases eq_or_lt_of_le (hL.trans hH) with heq | hlt
    · have : t = vl := le_antisymm (heq ▸ hH) hL
      rw [this]
      exact hl
    · have hpos : 0 < vh - vl := by linarith
      have := hK hl hh (a := (vh - t) / (vh - vl)) (b := (t - vl) / (vh - vl))
        (div_nonneg (by linarith) hpos.le) (div_nonneg (by linarith) hpos.le)
        (by field_simp; ring)
      convert this using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring

private theorem vert_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {t y lo hi : ℝ} (hlo : (t, lo) ∈ K)
    (hhi : (t, hi) ∈ K) (h1 : lo ≤ y) (h2 : y ≤ hi) : (t, y) ∈ K := by
  refine hK.segment_subset hlo hhi ?_
  rw [← Prod.image_mk_segment_right, segment_eq_Icc (h1.trans h2)]
  exact ⟨y, ⟨h1, h2⟩, rfl⟩

private theorem up_mem {K : Set (ℝ × ℝ)}
    (hup : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (1 : ℝ)) ∈ K)
    {t y lo : ℝ} (hlo : (t, lo) ∈ K) (h : lo ≤ y) : (t, y) ∈ K := by
  have := hup _ hlo (y - lo) (by linarith)
  convert this using 1
  ext <;> simp

private theorem down_mem {K : Set (ℝ × ℝ)}
    (hdn : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (-1 : ℝ)) ∈ K)
    {t y hi : ℝ} (hhi : (t, hi) ∈ K) (h : y ≤ hi) : (t, y) ∈ K := by
  have := hdn _ hhi (hi - y) (by linarith)
  convert this using 1
  ext <;> simp

/-! ### One cell -/

private theorem basePts_ok {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (L H : Option (BE (3 * n) KE))
    (hne : ∀ l ∈ L, ∀ h ∈ H, l.1.eval x ≤ h.1.eval x) :
    ∀ w ∈ basePts j₀ L H, LowOK x L (w.1.eval x) ∧ HighOK x H (w.1.eval x) := by
  rcases L with _ | l <;> rcases H with _ | h
  · simp [basePts]
  · simp [basePts]
  · simp [basePts]
  · have := hne l rfl h rfl
    intro w hw
    simp only [basePts, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp [this]
    · simp [this]

private theorem mem_bfuns {n : ℕ} {e f φ : Option (Fin n)} (h : φ ∈ bfuns e f) :
    (∃ i, φ = some i ∧ (e = some i ∨ f = some i)) ∨ (φ = none ∧ e = none ∧ f = none) := by
  rcases e with _ | e <;> rcases f with _ | f
  · simp only [bfuns, List.mem_singleton] at h
    exact Or.inr ⟨h, rfl, rfl⟩
  · simp only [bfuns, List.mem_singleton] at h
    exact Or.inl ⟨f, h, Or.inr rfl⟩
  · simp only [bfuns, List.mem_singleton] at h
    exact Or.inl ⟨e, h, Or.inl rfl⟩
  · simp only [bfuns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact Or.inl ⟨e, h, Or.inl rfl⟩
    · exact Or.inl ⟨f, h, Or.inr rfl⟩

private theorem phV_some {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) (t : ℝ) :
    phS x (some i) * t + phT x (some i) = lv true x i t := rfl

/-- The local data of a cell are consistent with the envelopes and the classification. -/
private structure CellCtx {n : ℕ} (x : Fin (3 * n) → ℝ) (us ls : List (Fin n))
    (c : Piece n × Piece n) : Prop where
  okU : PieceOK true x us c.1
  okL : PieceOK false x ls c.2

private theorem cell_anchor {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (j₀ : Fin (3 * n))
    (c : Piece n × Piece n) (cc : CellCtx x us ls c) :
    ∀ a ∈ ((localF j₀ xlo xhi c).eval (orc x)).1, a.ev x ∈ commonX x := by
  intro a ha
  simp only [localF, FreeM.eval_bind, FreeM.eval_pure] at ha
  set r := (crossF c.1.line c.2.line).eval (orc x) with hr
  set L := (optMaxF two_KE_le none [c.1.lo, c.2.lo, xlo, r.1]).eval (orc x) with hL
  set H := (optMinF two_KE_le none [c.1.hi, c.2.hi, xhi, r.2.1]).eval (orc x) with hH
  split at ha
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hok, hne⟩ := hok
    rw [nonemptyF_spec] at hne
    simp only [cellOut, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨w, hw, φ, hφ, rfl⟩ := ha
    obtain ⟨hLw, hHw⟩ := basePts_ok j₀ x L H hne w hw
    rw [hL, optMaxF_spec] at hLw
    rw [hH, optMinF_spec] at hHw
    simp only [lowOK_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, true_and] at hLw
    simp only [highOK_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, true_and] at hHw
    obtain ⟨hlu, hll, hlx, hlr⟩ := hLw
    obtain ⟨hhu, hhl, hhx, hhr⟩ := hHw
    set t := w.1.eval x
    have hcross := (crossF_spec x c.1.line c.2.line).1
    rw [ev_ptOn, mem_commonX_iff ctx]
    refine ⟨?_, ?_, hlx, hhx⟩
    · intro i hi
      have hU := cc.okU
      unfold PieceOK at hU
      rcases hpu : c.1.line with _ | e
      · rw [hpu] at hU; rw [hU] at hi; simp at hi
      rw [hpu] at hU
      have hei := hU.2.1 t hlu hhu i hi
      rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, he, _⟩
      · rw [hpu] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        simpa [phV_some] using hei
      · rcases hpl : c.2.line with _ | f
        · rw [hpl] at hk; simp at hk
        rw [hpl] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        have := (hcross e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) t).2 ⟨hlr, hhr, hok⟩
        rw [phV_some]
        exact this.trans hei
      · rw [hpu] at he; simp at he
    · intro i hi
      have hLo := cc.okL
      unfold PieceOK at hLo
      rcases hpl : c.2.line with _ | f
      · rw [hpl] at hLo; rw [hLo] at hi; simp at hi
      rw [hpl] at hLo
      have hfi := hLo.2.1 t hll hhl i hi
      rw [lv_false, lv_false, neg_le_neg_iff] at hfi
      rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, _, hf⟩
      · rcases hpu : c.1.line with _ | e
        · rw [hpu] at hk; simp at hk
        rw [hpu] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        have := (hcross e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) t).2 ⟨hlr, hhr, hok⟩
        rw [phV_some]
        exact hfi.trans this
      · rw [hpl] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        simpa [phV_some] using hfi
      · rw [hpl] at hf; simp at hf
  · simp at ha

private theorem cell_ray {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (j₀ : Fin (3 * n))
    (c : Piece n × Piece n) (cc : CellCtx x us ls c) :
    ∀ ρ ∈ ((localF j₀ xlo xhi c).eval (orc x)).2,
      ∀ i : Fin n, x (ia i) * (ρ.ev x).1 + x (ib i) * (ρ.ev x).2 ≤ 0 := by
  intro ρ hρ i
  simp only [localF, FreeM.eval_bind, FreeM.eval_pure] at hρ
  set r := (crossF c.1.line c.2.line).eval (orc x) with hr
  set L := (optMaxF two_KE_le none [c.1.lo, c.2.lo, xlo, r.1]).eval (orc x) with hL
  set H := (optMinF two_KE_le none [c.1.hi, c.2.hi, xhi, r.2.1]).eval (orc x) with hH
  have hU := cc.okU
  have hLo := cc.okL
  unfold PieceOK at hU hLo
  have hcr := crossF_spec x c.1.line c.2.line
  split at hρ
  · simp only [cellOut, List.mem_append, List.mem_flatMap] at hρ
    rcases hρ with (hρ | hρ) | ⟨φ, hφ, hρ⟩
    · -- upward ray: no upper constraints
      split at hρ
      · rename_i he
        simp only [List.mem_singleton] at hρ
        subst hρ
        simp only [ev_vecB, mul_zero, zero_add, mul_one]
        rcases hpu : c.1.line with _ | e
        · rw [hpu] at hU
          have : ¬ 0 < x (ib i) := fun hb => by
            have := (ctx.hus i).2 hb; rw [hU] at this; simp at this
          linarith
        · rw [hpu] at he; simp at he
      · simp at hρ
    · split at hρ
      · rename_i hf
        simp only [List.mem_singleton] at hρ
        subst hρ
        simp only [ev_vecB, mul_zero, zero_add, mul_neg, mul_one, neg_nonpos]
        rcases hpl : c.2.line with _ | f
        · rw [hpl] at hLo
          have : ¬ x (ib i) < 0 := fun hb => by
            have := (ctx.hls i).2 hb; rw [hLo] at this; simp at this
          linarith
        · rw [hpl] at hf; simp at hf
      · simp at hρ
    · rcases hρ with hρ | hρ
      · -- leftward ray
        split at hρ
        · rename_i hLn
          simp only [List.mem_singleton] at hρ
          subst hρ
          simp only [ev_leftRay]
          have hLn' : L = none := Option.isNone_iff_eq_none.1 hLn
          rw [hL, optMaxF_none] at hLn'
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, true_and] at hLn'
          obtain ⟨hlu, hll, hlx, hlr⟩ := hLn'
          have hvm := ctx.hxlo0 hlx
          rcases classify ctx i with hi | hi | hi | hi
          · rw [dirU_left x i ((ctx.hus i).1 hi)]
            rcases hpu : c.1.line with _ | e
            · rw [hpu] at hU; rw [hU] at hi; simp at hi
            rw [hpu] at hU
            have hmax := hU.2.2.2 hlu i hi
            rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, he, _⟩
            · rw [hpu] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmax
            · rcases hpl : c.2.line with _ | f
              · rw [hpl] at hk; simp at hk
              rw [hpl] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmax.trans (hcr.2.2.1 e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) hlr)
            · rw [hpu] at he; simp at he
          · rw [dirL_left x i ((ctx.hls i).1 hi)]
            rcases hpl : c.2.line with _ | f
            · rw [hpl] at hLo; rw [hLo] at hi; simp at hi
            rw [hpl] at hLo
            have hmin := hLo.2.2.2 hll i hi
            rw [sl_false, sl_false, neg_le_neg_iff] at hmin
            rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, _, hf⟩
            · rcases hpu : c.1.line with _ | e
              · rw [hpu] at hk; simp at hk
              rw [hpu] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact (hcr.2.2.1 e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) hlr).trans hmin
            · rw [hpl] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmin
            · rw [hpl] at hf; simp at hf
          · obtain ⟨hb, ha⟩ := (ctx.hvp i).1 hi
            rw [hb]; nlinarith
          · rw [hvm] at hi; simp at hi
        · simp at hρ
      · -- rightward ray
        split at hρ
        · rename_i hHn
          simp only [List.mem_singleton] at hρ
          subst hρ
          simp only [ev_rightRay]
          have hHn' : H = none := Option.isNone_iff_eq_none.1 hHn
          rw [hH, optMinF_none] at hHn'
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, true_and] at hHn'
          obtain ⟨hhu, hhl, hhx, hhr⟩ := hHn'
          have hvp := ctx.hxhi0 hhx
          rcases classify ctx i with hi | hi | hi | hi
          · rw [dirU_right x i ((ctx.hus i).1 hi)]
            rcases hpu : c.1.line with _ | e
            · rw [hpu] at hU; rw [hU] at hi; simp at hi
            rw [hpu] at hU
            have hmin := hU.2.2.1 hhu i hi
            rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, he, _⟩
            · rw [hpu] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmin
            · rcases hpl : c.2.line with _ | f
              · rw [hpl] at hk; simp at hk
              rw [hpl] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact (hcr.2.1 e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) hhr).trans hmin
            · rw [hpu] at he; simp at he
          · rw [dirL_right x i ((ctx.hls i).1 hi)]
            rcases hpl : c.2.line with _ | f
            · rw [hpl] at hLo; rw [hLo] at hi; simp at hi
            rw [hpl] at hLo
            have hmax := hLo.2.2.1 hhl i hi
            rw [sl_false, sl_false, neg_le_neg_iff] at hmax
            rcases mem_bfuns hφ with ⟨k, rfl, hk | hk⟩ | ⟨rfl, _, hf⟩
            · rcases hpu : c.1.line with _ | e
              · rw [hpu] at hk; simp at hk
              rw [hpu] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmax.trans (hcr.2.1 e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) hhr)
            · rw [hpl] at hk; simp only [Option.some.injEq] at hk; subst hk
              exact hmax
            · rw [hpl] at hf; simp at hf
          · rw [hvp] at hi; simp at hi
          · obtain ⟨hb, ha⟩ := (ctx.hvm i).1 hi
            rw [hb]; nlinarith
        · simp at hρ
  · simp at hρ

private theorem cell_cover {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (j₀ : Fin (3 * n))
    (c : Piece n × Piece n) (cc : CellCtx x us ls c) (z : ℝ × ℝ) (hz : z ∈ commonX x)
    (h1 : InPiece x c.1 z.1) (h2 : InPiece x c.2 z.1) :
    z ∈ (HalfPlaneShape.polygon (((localF j₀ xlo xhi c).eval (orc x)).1.map (BP.ev x))
      (((localF j₀ xlo xhi c).eval (orc x)).2.map (BP.ev x))).carrier := by
  obtain ⟨hzU, hzL, hzlo, hzhi⟩ := (mem_commonX_iff ctx z).1 hz
  have hU := cc.okU
  have hLo := cc.okL
  unfold PieceOK at hU hLo
  set t := z.1 with ht
  set y := z.2 with hy
  have hcr := crossF_spec x c.1.line c.2.line
  set r := (crossF c.1.line c.2.line).eval (orc x) with hr
  have hrt : LowOK x r.1 t ∧ HighOK x r.2.1 t ∧ r.2.2 = true := by
    rcases hpu : c.1.line with _ | e
    · rw [hpu] at hcr; rw [hcr.2.2.2 (Or.inl rfl)]; simp
    rcases hpl : c.2.line with _ | f
    · rw [hpu, hpl] at hcr; rw [hcr.2.2.2 (Or.inr rfl)]; simp
    rw [hpu] at hU
    rw [hpl] at hLo
    apply (hcr.1 e (by rw [hpu]; rfl) f (by rw [hpl]; rfl) t).1
    exact (hzL f hLo.1).trans (hzU e hU.1)
  set L := (optMaxF two_KE_le none [c.1.lo, c.2.lo, xlo, r.1]).eval (orc x) with hL
  set H := (optMinF two_KE_le none [c.1.hi, c.2.hi, xhi, r.2.1]).eval (orc x) with hH
  have hLt : LowOK x L t := by
    rw [hL, optMaxF_spec]
    simp only [lowOK_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, true_and]
    exact ⟨h1.1, h2.1, hzlo, hrt.1⟩
  have hHt : HighOK x H t := by
    rw [hH, optMinF_spec]
    simp only [highOK_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, true_and]
    exact ⟨h1.2, h2.2, hzhi, hrt.2.1⟩
  have hne : (nonemptyF L H).eval (orc x) = true := by
    rw [nonemptyF_spec]
    intro l hl h hh
    have a1 : l.1.eval x ≤ t := hLt l hl
    have a2 : t ≤ h.1.eval x := hHt h hh
    linarith
  have hout : (localF j₀ xlo xhi c).eval (orc x) = cellOut j₀ c.1.line c.2.line L H := by
    simp only [localF, FreeM.eval_bind, FreeM.eval_pure]
    rw [← hr, ← hL, ← hH, hne, hrt.2.2]
    rfl
  rw [hout]
  set K := (HalfPlaneShape.polygon ((cellOut j₀ c.1.line c.2.line L H).1.map (BP.ev x))
    ((cellOut j₀ c.1.line c.2.line L H).2.map (BP.ev x))).carrier
  have hK : Convex ℝ K := convex_polygon _ _
  have hray : ∀ ρ ∈ (cellOut j₀ c.1.line c.2.line L H).2,
      ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ρ.ev x ∈ K :=
    fun ρ hρ k hk s hs => add_ray_mem_polygon hk (List.mem_map_of_mem hρ) hs
  have hchain : ∀ φ ∈ bfuns c.1.line c.2.line, (t, phS x φ * t + phT x φ) ∈ K := by
    intro φ hφ
    apply chain_mem hK j₀ x L H (phS x φ) (phT x φ) _ _ _ t hLt hHt
    · intro w hw
      have : ptOn j₀ φ w ∈ (cellOut j₀ c.1.line c.2.line L H).1 := by
        simp only [cellOut, List.mem_flatMap, List.mem_map]
        exact ⟨w, hw, φ, hφ, rfl⟩
      have := anchor_mem_polygon (R := (cellOut j₀ c.1.line c.2.line L H).2.map (BP.ev x))
        (List.mem_map_of_mem (f := BP.ev x) this)
      simpa using this
    · intro hLn k hk s hs
      have hmem : leftRay j₀ φ ∈ (cellOut j₀ c.1.line c.2.line L H).2 := by
        simp only [cellOut, List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨φ, hφ, Or.inl ?_⟩
        simp [hLn]
      simpa using hray _ hmem k hk s hs
    · intro hHn k hk s hs
      have hmem : rightRay j₀ φ ∈ (cellOut j₀ c.1.line c.2.line L H).2 := by
        simp only [cellOut, List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨φ, hφ, Or.inr ?_⟩
        simp [hHn]
      simpa using hray _ hmem k hk s hs
  have hzeq : z = (t, y) := rfl
  rw [hzeq]
  rcases hpu : c.1.line with _ | e <;> rcases hpl : c.2.line with _ | f
  · have h0 := hchain none (by rw [hpu, hpl]; simp [bfuns])
    simp only [phS, phT, zero_mul, add_zero] at h0
    have hup : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (1 : ℝ)) ∈ K := by
      intro k hk s hs
      have := hray (vecB j₀ 0 1) (by simp [cellOut, hpu]) k hk s hs
      simpa using this
    have hdn : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (-1 : ℝ)) ∈ K := by
      intro k hk s hs
      have := hray (vecB j₀ 0 (-1)) (by simp [cellOut, hpl]) k hk s hs
      simpa using this
    rcases le_total 0 y with hy0 | hy0
    · exact up_mem hup h0 hy0
    · exact down_mem hdn h0 hy0
  · rw [hpl] at hLo
    have h0 := hchain (some f) (by rw [hpu, hpl]; simp [bfuns])
    rw [phV_some] at h0
    have hup : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (1 : ℝ)) ∈ K := by
      intro k hk s hs
      have := hray (vecB j₀ 0 1) (by simp [cellOut, hpu]) k hk s hs
      simpa using this
    exact up_mem hup h0 (hzL f hLo.1)
  · rw [hpu] at hU
    have h0 := hchain (some e) (by rw [hpu, hpl]; simp [bfuns])
    rw [phV_some] at h0
    have hdn : ∀ k ∈ K, ∀ s : ℝ, 0 ≤ s → k + s • ((0 : ℝ), (-1 : ℝ)) ∈ K := by
      intro k hk s hs
      have := hray (vecB j₀ 0 (-1)) (by simp [cellOut, hpl]) k hk s hs
      simpa using this
    exact down_mem hdn h0 (hzU e hU.1)
  · rw [hpu] at hU
    rw [hpl] at hLo
    have he := hchain (some e) (by rw [hpu, hpl]; simp [bfuns])
    have hf := hchain (some f) (by rw [hpu, hpl]; simp [bfuns])
    rw [phV_some] at he hf
    exact vert_mem hK hf he (hzL f hLo.1) (hzU e hU.1)

/-! ### All cells -/

private theorem cells_correct {n : ℕ} {x : Fin (3 * n) → ℝ} {us ls vp vm : List (Fin n)}
    {xlo xhi : Option (BE (3 * n) KE)} (ctx : Ctx x us ls vp vm xlo xhi) (j₀ : Fin (3 * n))
    (P L : List (Piece n)) (hP : WC P) (hL : WC L) (hP0 : ∀ p ∈ P.head?, p.lo = none)
    (hL0 : ∀ q ∈ L.head?, q.lo = none) (hPok : ∀ pc ∈ P, PieceOK true x us pc)
    (hLok : ∀ pc ∈ L, PieceOK false x ls pc) :
    (HalfPlaneShape.polygon
      (((cellsF j₀ xlo xhi ((walk P L).eval (orc x))).eval (orc x)).1.map (BP.ev x))
      (((cellsF j₀ xlo xhi ((walk P L).eval (orc x))).eval (orc x)).2.map (BP.ev x))).carrier =
      commonX x := by
  set cs := (walk P L).eval (orc x) with hcs
  obtain ⟨hw1, -, -, hw4⟩ := walk_spec x _ P L le_rfl
  rw [← hcs] at hw1 hw4
  obtain ⟨m1, m2, m3, m4⟩ := cellsF_mem j₀ x xlo xhi cs
  have hcc : ∀ c ∈ cs, CellCtx x us ls c := fun c hc =>
    ⟨hPok c.1 (hw1 c hc).1, hLok c.2 (hw1 c hc).2⟩
  apply Subset.antisymm
  · apply polygon_subset (convex_commonX x)
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨c, hc, hac⟩ := m1 a' ha'
      exact cell_anchor ctx j₀ c (hcc c hc) a' hac
    · intro ρ hρ
      obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.1 hρ
      obtain ⟨c, hc, hρc⟩ := m2 ρ' hρ'
      exact rec_commonX x _ (cell_ray ctx j₀ c (hcc c hc) ρ' hρc)
  · intro z hz
    obtain ⟨c, hc, hin1, hin2⟩ := hw4 hP hL z.1
      (fun p hp => by rw [hP0 p hp]; simp) (fun q hq => by rw [hL0 q hq]; simp)
    have := cell_cover ctx j₀ c (hcc c hc) z hz hin1 hin2
    refine polygon_mono (fun a ha => ?_) (fun ρ hρ => ?_) this
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      exact List.mem_map_of_mem (m3 c hc a' ha')
    · obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.1 hρ
      exact List.mem_map_of_mem (m4 c hc ρ' hρ')

end Correct

/-! ## The dimension of the output -/

/-- Cost bound of difference vectors. -/
private abbrev KW : ℕ := 49

/-- Cost bound of output coordinates. -/
private abbrev KO : ℕ := 49

private theorem KP_le_KW : KP ≤ KW := by norm_num [KP, KW]
private theorem KP_le_KO : KP ≤ KO := by norm_num [KP, KO]
private theorem KW_le_KO : KW ≤ KO := by norm_num [KW, KO]

section Classify

/-- The difference of two points. -/
private def vsubB {N : ℕ} (a b : BP N KP) : BP N KW :=
  (⟨esub a.1.1 b.1.1, by have := a.1.2; have := b.1.2; simp [KP, KW] at *; omega⟩,
    ⟨esub a.2.1 b.2.1, by have := a.2.2; have := b.2.2; simp [KP, KW] at *; omega⟩)

@[simp] private theorem ev_vsubB {N : ℕ} (x : Fin N → ℝ) (a b : BP N KP) :
    (vsubB a b).ev x = a.ev x - b.ev x := by
  simp [vsubB, BP.ev]

/-- The cross product of two vectors. -/
private def crossT {N : ℕ} (d w : BP N KW) : Expr N := esub (emul d.1.1 w.2.1) (emul w.1.1 d.2.1)

private theorem cost_crossT {N : ℕ} (d w : BP N KW) : (crossT d w).cost ≤ KT := by
  have := d.1.2; have := d.2.2; have := w.1.2; have := w.2.2
  simp only [crossT, cost_esub, cost_emul, KT, KW] at *; omega

@[simp] private theorem eval_crossT {N : ℕ} (x : Fin N → ℝ) (d w : BP N KW) :
    (crossT d w).eval x = cross (d.ev x) (w.ev x) := by
  simp [crossT, cross, BP.ev]

/-- The coordinate of a point along `d`, measured from `a0`. -/
private def keyT {N : ℕ} (d : BP N KW) (a0 a : BP N KP) : Expr N :=
  eadd (emul (esub a.1.1 a0.1.1) d.1.1) (emul (esub a.2.1 a0.2.1) d.2.1)

private theorem cost_keyT {N : ℕ} (d : BP N KW) (a0 a : BP N KP) : (keyT d a0 a).cost ≤ 199 := by
  have := d.1.2; have := d.2.2; have := a.1.2; have := a.2.2; have := a0.1.2; have := a0.2.2
  simp only [keyT, cost_esub, cost_emul, cost_eadd, KP, KW] at *; omega

@[simp] private theorem eval_keyT {N : ℕ} (x : Fin N → ℝ) (d : BP N KW) (a0 a : BP N KP) :
    (keyT d a0 a).eval x = dot (a.ev x - a0.ev x) (d.ev x) := by
  simp [keyT, dot, BP.ev]

/-- The inner product of a ray with `d`. -/
private def dotT {N : ℕ} (r : BP N KP) (d : BP N KW) : Expr N :=
  eadd (emul r.1.1 d.1.1) (emul r.2.1 d.2.1)

private theorem cost_dotT {N : ℕ} (r : BP N KP) (d : BP N KW) : (dotT r d).cost ≤ 149 := by
  have := d.1.2; have := d.2.2; have := r.1.2; have := r.2.2
  simp only [dotT, cost_emul, cost_eadd, KP, KW] at *; omega

@[simp] private theorem eval_dotT {N : ℕ} (x : Fin N → ℝ) (r : BP N KP) (d : BP N KW) :
    (dotT r d).eval x = dot (r.ev x) (d.ev x) := by
  simp [dotT, dot, BP.ev]

/-- Whether a vector is nonzero. -/
private def nzF {N : ℕ} (w : BP N KW) : Alg N Bool := do
  let z1 ← ask .zero w.1.1 (by have := w.1.2; simp [KT, KW] at *; omega)
  if z1 then do
    let z2 ← ask .zero w.2.1 (by have := w.2.2; simp [KT, KW] at *; omega)
    pure !z2
  else pure true

private theorem eval_nzF {N : ℕ} (x : Fin N → ℝ) (w : BP N KW) :
    (nzF w).eval (orc x) = decide (w.ev x ≠ 0) := by
  simp only [nzF, FreeM.eval_bind, eval_ask, testDec_zero]
  by_cases h1 : w.1.1.eval x = 0
  · by_cases h2 : w.2.1.eval x = 0
    · have : w.ev x = 0 := Prod.ext h1 h2
      simp [h1, h2, this]
    · have : w.ev x ≠ 0 := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, this]
  · have : w.ev x ≠ 0 := fun h => h1 (congrArg Prod.fst h)
    simp [h1, this]

private theorem countQueries_nzF_le {N : ℕ} (x : Fin N → ℝ) (w : BP N KW) :
    (nzF w).countQueries (orc x) ≤ 2 := by
  simp only [nzF, FreeM.countQueries_bind, countQueries_ask]
  split <;> simp

/-- Whether a vector is not parallel to `d`. -/
private def npF {N : ℕ} (d w : BP N KW) : Alg N Bool := do
  let z ← ask .zero (crossT d w) (cost_crossT d w)
  pure !z

private theorem eval_npF {N : ℕ} (x : Fin N → ℝ) (d w : BP N KW) :
    (npF d w).eval (orc x) = decide (cross (d.ev x) (w.ev x) ≠ 0) := by
  simp [npF]

private theorem countQueries_npF_le {N : ℕ} (x : Fin N → ℝ) (d w : BP N KW) :
    (npF d w).countQueries (orc x) ≤ 1 := by
  simp [npF]

/-- The key of `a` is smaller than the key of `c`. -/
private def ltKeyF {N : ℕ} (d : BP N KW) (a0 : BP N KP) (a c : BP N KP) : Alg N Bool :=
  ask .positive (esub (keyT d a0 c) (keyT d a0 a)) (by
    have := cost_keyT d a0 c; have := cost_keyT d a0 a; simp [KT] at *; omega)

/-- The key of `a` is larger than the key of `c`. -/
private def gtKeyF {N : ℕ} (d : BP N KW) (a0 : BP N KP) (a c : BP N KP) : Alg N Bool :=
  ask .positive (esub (keyT d a0 a) (keyT d a0 c)) (by
    have := cost_keyT d a0 c; have := cost_keyT d a0 a; simp [KT] at *; omega)

/-- The ray points along `d`. -/
private def posF {N : ℕ} (d : BP N KW) (r : BP N KP) : Alg N Bool :=
  ask .positive (dotT r d) (by have := cost_dotT r d; simp [KT] at *; omega)

/-- The ray points against `d`. -/
private def negF {N : ℕ} (d : BP N KW) (r : BP N KP) : Alg N Bool :=
  ask .positive (eneg (dotT r d)) (by have := cost_dotT r d; simp [KT] at *; omega)

/-- Decide the dimension of the polyhedron generated by anchors `A` and rays `R`, and return
it with the matching shape constructor. -/
private def classifyF {N : ℕ} (A R : List (BP N KP)) : Alg N (HalfPlaneShape (BE N KO)) :=
  match A with
  | [] => pure .empty
  | a0 :: As => do
      let W := As.map (fun a => vsubB a a0) ++ R.map (BP.up KP_le_KW)
      let d? ← findF nzF W
      match d? with
      | none => pure (.point (a0.up KP_le_KO))
      | some d => do
          let w? ← findF (npF d) W
          match w? with
          | some _ =>
              pure (.polygon ((a0 :: As).map (BP.up KP_le_KO)) (R.map (BP.up KP_le_KO)))
          | none => do
              let amin ← argF (ltKeyF d a0) a0 As
              let amax ← argF (gtKeyF d a0) a0 As
              let rp ← findF (posF d) R
              let rm ← findF (negF d) R
              pure (match rp, rm with
                | some _, some _ => .line (a0.up KP_le_KO) (d.up KW_le_KO)
                | some r, none => .ray (amin.up KP_le_KO) (r.up KP_le_KO)
                | none, some r => .ray (amax.up KP_le_KO) (r.up KP_le_KO)
                | none, none => .segment (amin.up KP_le_KO) (amax.up KP_le_KO))

/-- The validity conditions of a shape other than the count of edges. -/
private def ValidShape : HalfPlaneShape ℝ → Prop
  | .empty | .point _ => True
  | .segment p q => p ≠ q
  | .ray _ v | .line _ v => v ≠ 0
  | s@(.polygon _ _) => (interior s.carrier).Nonempty

/-- Evaluate every coordinate of a shape. -/
private noncomputable def shapeEv {N : ℕ} {K : ℕ} (x : Fin N → ℝ) (s : HalfPlaneShape (BE N K)) :
    HalfPlaneShape ℝ :=
  s.map fun e => e.1.eval x

private theorem map_up_ev {N : ℕ} {K K' : ℕ} (x : Fin N → ℝ) (h : K ≤ K') (p : BP N K) :
    Prod.map (fun e : BE N K' => e.1.eval x) (fun e : BE N K' => e.1.eval x) (p.up h) = p.ev x :=
  rfl

private theorem classifyF_spec {N : ℕ} (x : Fin N → ℝ) (A R : List (BP N KP)) :
    (shapeEv x ((classifyF A R).eval (orc x))).carrier =
        (HalfPlaneShape.polygon (A.map (BP.ev x)) (R.map (BP.ev x))).carrier ∧
      ValidShape (shapeEv x ((classifyF A R).eval (orc x))) := by
  rcases A with _ | ⟨a0, As⟩
  · simp only [classifyF, FreeM.eval_pure, shapeEv, HalfPlaneShape.map, List.map_nil,
      polygon_nil]
    exact ⟨rfl, trivial⟩
  set W := As.map (fun a => vsubB a a0) ++ R.map (BP.up KP_le_KW) with hW
  have hWev : W.map (BP.ev x) = (As.map (BP.ev x)).map (· - a0.ev x) ++ R.map (BP.ev x) := by
    simp [hW, Function.comp_def]
  have hfind := eval_findF x nzF W
  simp only [eval_nzF] at hfind
  simp only [classifyF, FreeM.eval_bind]
  rw [← hW]
  rcases hd : (findF nzF W).eval (orc x) with _ | d
  · -- every generator vanishes
    simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, map_up_ev]
    rw [hfind, List.find?_eq_none] at hd
    refine ⟨?_, trivial⟩
    simp only [HalfPlaneShape.carrier, List.map_cons]
    symm
    apply polygon_eq_point
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have := hd (vsubB a' a0) (List.mem_append_left _ (List.mem_map_of_mem ha'))
      simp only [decide_eq_true_eq, not_not] at this
      simpa using this
    · intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      have := hd (r'.up KP_le_KW) (List.mem_append_right _ (List.mem_map_of_mem hr'))
      simp only [decide_eq_true_eq, not_not] at this
      simpa using this
  rw [hfind] at hd
  have hdW : d ∈ W := List.mem_of_find?_eq_some hd
  have hd0 : d.ev x ≠ 0 := by simpa using List.find?_some hd
  have hfind2 := eval_findF x (npF d) W
  simp only [eval_npF] at hfind2
  simp only [FreeM.eval_bind]
  rcases hw : (findF (npF d) W).eval (orc x) with _ | w
  · -- all generators are parallel to `d`
    rw [hfind2, List.find?_eq_none] at hw
    have hpar : ∀ w ∈ W, cross (d.ev x) (w.ev x) = 0 := fun w h => by simpa using hw w h
    have hA : ∀ a ∈ (a0 :: As).map (BP.ev x), cross (d.ev x) (a - a0.ev x) = 0 := by
      intro a ha
      rcases List.mem_cons.1 (by simpa using ha : a ∈ (a0.ev x) :: As.map (BP.ev x)) with
        rfl | ha
      · simp [cross]
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        simpa using hpar (vsubB a' a0) (List.mem_append_left _ (List.mem_map_of_mem ha'))
    have hRc : ∀ r ∈ R.map (BP.ev x), cross (d.ev x) r = 0 := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      simpa using hpar (r'.up KP_le_KW) (List.mem_append_right _ (List.mem_map_of_mem hr'))
    obtain ⟨hmin1, hmin2⟩ := argF_spec x (ltKeyF d a0) (fun a => dot (a.ev x - a0.ev x) (d.ev x))
      (fun a c => by simp [ltKeyF]) As a0
    obtain ⟨hmax1, hmax2⟩ := argF_spec x (gtKeyF d a0)
      (fun a => -dot (a.ev x - a0.ev x) (d.ev x)) (fun a c => by simp [gtKeyF]) As a0
    set amin := (argF (ltKeyF d a0) a0 As).eval (orc x)
    set amax := (argF (gtKeyF d a0) a0 As).eval (orc x)
    have hmin' : amin.ev x ∈ (a0 :: As).map (BP.ev x) := List.mem_map_of_mem hmin1
    have hmax' : amax.ev x ∈ (a0 :: As).map (BP.ev x) := List.mem_map_of_mem hmax1
    have hlo : ∀ a ∈ (a0 :: As).map (BP.ev x),
        dot (amin.ev x - a0.ev x) (d.ev x) ≤ dot (a - a0.ev x) (d.ev x) := by
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      exact hmin2 a' ha'
    have hhi : ∀ a ∈ (a0 :: As).map (BP.ev x),
        dot (a - a0.ev x) (d.ev x) ≤ dot (amax.ev x - a0.ev x) (d.ev x) := by
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have := hmax2 a' ha'
      linarith
    have hp := eval_findF x (posF d) R
    have hm := eval_findF x (negF d) R
    simp only [posF, negF, eval_ask, testDec_positive, eval_dotT, eval_eneg, neg_pos] at hp hm
    simp only [FreeM.eval_bind]
    simp only [List.map_cons] at hA hmin' hmax' hlo hhi
    rcases hrp : (findF (posF d) R).eval (orc x) with _ | rp <;>
      rcases hrm : (findF (negF d) R).eval (orc x) with _ | rm
    · -- a segment
      rw [hp, List.find?_eq_none] at hrp
      rw [hm, List.find?_eq_none] at hrm
      have hR0 : ∀ r ∈ R.map (BP.ev x), dot r (d.ev x) = 0 := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        have h1 := hrp r' hr'
        have h2 := hrm r' hr'
        simp only [decide_eq_true_eq] at h1 h2
        linarith [not_lt.1 h1, not_lt.1 h2]
      simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, map_up_ev]
      refine ⟨?_, ?_⟩
      · simp only [HalfPlaneShape.carrier, List.map_cons]
        exact (polygon_eq_segment hd0 hA hR0 hRc hmin' hmax' hlo hhi).symm
      · change amin.ev x ≠ amax.ev x
        intro heq
        rcases List.mem_append.1 hdW with hda | hdr
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hda
          have hka : dot (a.ev x - a0.ev x) ((vsubB a a0).ev x) =
              dot ((vsubB a a0).ev x) ((vsubB a a0).ev x) := by simp
          have h1 := hhi (a.ev x) (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
          have h2 := hlo (a0.ev x) List.mem_cons_self
          rw [heq, show dot (a0.ev x - a0.ev x) ((vsubB a a0).ev x) = 0 by simp [dot]] at h2
          have := dot_self_pos hd0
          rw [hka] at h1
          linarith
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hdr
          have := hR0 (r.ev x) (List.mem_map_of_mem hr)
          have hpos := dot_self_pos hd0
          simp only [BP.ev_up] at hpos this
          linarith
    · -- a ray against `d`
      rw [hp, List.find?_eq_none] at hrp
      rw [hm] at hrm
      have hrm1 : rm ∈ R := List.mem_of_find?_eq_some hrm
      have hrm2 : dot (rm.ev x) (d.ev x) < 0 := by simpa using List.find?_some hrm
      simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, map_up_ev]
      have hnd : -d.ev x ≠ 0 := neg_ne_zero.2 hd0
      have hdotn : ∀ u : ℝ × ℝ, dot u (-d.ev x) = -dot u (d.ev x) := by
        intro u; simp [dot]; ring
      have hcrn : ∀ u : ℝ × ℝ, cross (-d.ev x) u = -cross (d.ev x) u := by
        intro u; simp [cross]; ring
      refine ⟨?_, ?_⟩
      · simp only [HalfPlaneShape.carrier, List.map_cons]
        refine (polygon_eq_ray hnd (fun a ha => by rw [hcrn, hA a ha, neg_zero])
          (fun r hr => by rw [hcrn, hRc r hr, neg_zero]) (fun r hr => ?_)
          (List.mem_map_of_mem hrm1) (by rw [hdotn]; linarith) hmax'
          (fun a ha => by rw [hdotn, hdotn]; linarith [hhi a ha])).symm
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        have := hrp r' hr'
        simp only [decide_eq_true_eq, not_lt] at this
        rw [hdotn]; linarith
      · change rm.ev x ≠ 0
        intro h0
        rw [h0] at hrm2
        simp [dot] at hrm2
    · -- a ray along `d`
      rw [hm, List.find?_eq_none] at hrm
      rw [hp] at hrp
      have hrp1 : rp ∈ R := List.mem_of_find?_eq_some hrp
      have hrp2 : 0 < dot (rp.ev x) (d.ev x) := by simpa using List.find?_some hrp
      simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, map_up_ev]
      refine ⟨?_, ?_⟩
      · simp only [HalfPlaneShape.carrier, List.map_cons]
        refine (polygon_eq_ray hd0 hA hRc (fun r hr => ?_) (List.mem_map_of_mem hrp1) hrp2
          hmin' hlo).symm
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        have := hrm r' hr'
        simp only [decide_eq_true_eq, not_lt] at this
        exact this
      · change rp.ev x ≠ 0
        intro h0
        rw [h0] at hrp2
        simp [dot] at hrp2
    · -- a line
      rw [hp] at hrp
      rw [hm] at hrm
      have hrp1 : rp ∈ R := List.mem_of_find?_eq_some hrp
      have hrp2 : 0 < dot (rp.ev x) (d.ev x) := by simpa using List.find?_some hrp
      have hrm1 : rm ∈ R := List.mem_of_find?_eq_some hrm
      have hrm2 : dot (rm.ev x) (d.ev x) < 0 := by simpa using List.find?_some hrm
      simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, map_up_ev]
      refine ⟨?_, hd0⟩
      simp only [HalfPlaneShape.carrier, List.map_cons]
      exact (polygon_eq_line hd0 hA hRc (List.mem_map_of_mem hrp1) hrp2
        (List.mem_map_of_mem hrm1) hrm2).symm
  · -- two independent generators
    rw [hfind2] at hw
    have hwW : w ∈ W := List.mem_of_find?_eq_some hw
    have hw0 : cross (d.ev x) (w.ev x) ≠ 0 := by simpa using List.find?_some hw
    simp only [FreeM.eval_pure, shapeEv, HalfPlaneShape.map, List.map_map]
    have hev : ∀ (K : ℕ) (h : KP ≤ K) (l : List (BP N KP)),
        List.map (Prod.map (fun e : BE N K => e.1.eval x) (fun e : BE N K => e.1.eval x) ∘
          BP.up h) l = l.map (BP.ev x) := fun _ _ _ => rfl
    rw [hev, hev]
    refine ⟨rfl, ?_⟩
    change (interior (HalfPlaneShape.polygon ((a0 :: As).map (BP.ev x))
      (R.map (BP.ev x))).carrier).Nonempty
    simp only [List.map_cons]
    have hmemW : ∀ u ∈ W, u.ev x ∈ (As.map (BP.ev x)).map (· - a0.ev x) ++ R.map (BP.ev x) := by
      intro u hu
      rw [← hWev]
      exact List.mem_map_of_mem hu
    exact interior_polygon_nonempty (hmemW d hdW) (hmemW w hwW) hw0

private theorem countQueries_classifyF_le {N : ℕ} (x : Fin N → ℝ) (A R : List (BP N KP)) :
    (classifyF A R).countQueries (orc x) ≤ 5 * (A.length + R.length) := by
  rcases A with _ | ⟨a0, As⟩
  · simp [classifyF]
  set W := As.map (fun a => vsubB a a0) ++ R.map (BP.up KP_le_KW) with hW
  have hWl : W.length = As.length + R.length := by simp [hW]
  have h1 := countQueries_findF_le x nzF 2 (countQueries_nzF_le x) W
  simp only [classifyF, FreeM.countQueries_bind, List.length_cons]
  rw [← hW]
  split
  · simp only [FreeM.countQueries_pure]; rw [hWl] at h1; omega
  · rename_i d _
    have h2 := countQueries_findF_le x (npF d) 1 (countQueries_npF_le x d) W
    simp only [FreeM.countQueries_bind]
    split
    · simp only [FreeM.countQueries_pure]; rw [hWl] at h1 h2; omega
    · have h3 := countQueries_argF_le x (ltKeyF d a0) 1 (fun a b => by simp [ltKeyF]) As a0
      have h4 := countQueries_argF_le x (gtKeyF d a0) 1 (fun a b => by simp [gtKeyF]) As a0
      have h5 := countQueries_findF_le x (posF d) 1 (fun r => by simp [posF]) R
      have h6 := countQueries_findF_le x (negF d) 1 (fun r => by simp [negF]) R
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
      rw [hWl] at h1 h2
      omega

private theorem slots_classifyF_le {N : ℕ} (x : Fin N → ℝ) (A R : List (BP N KP)) :
    ((classifyF A R).eval (orc x)).slots ≤ 2 * (A.length + R.length) + 4 := by
  rcases A with _ | ⟨a0, As⟩
  · simp [classifyF, HalfPlaneShape.slots]
  simp only [classifyF, FreeM.eval_bind]
  split
  · simp [HalfPlaneShape.slots]
  · simp only [FreeM.eval_bind]
    split
    · simp [HalfPlaneShape.slots]
    · simp only [FreeM.eval_bind, FreeM.eval_pure]
      split <;> simp [HalfPlaneShape.slots]

end Classify

/-! ## The whole algorithm -/

section Algorithm

private theorem cost_eA_le {n : ℕ} (i : Fin n) : (eA i).cost ≤ KT := by simp [KT]
private theorem cost_eB_le {n : ℕ} (i : Fin n) : (eB i).cost ≤ KT := by simp [KT]
private theorem cost_eneg_eA_le {n : ℕ} (i : Fin n) : (eneg (eA i)).cost ≤ KT := by simp [KT]
private theorem cost_eneg_eB_le {n : ℕ} (i : Fin n) : (eneg (eB i)).cost ≤ KT := by simp [KT]

/-- The half-plane bounds `y` from above. -/
private def isU {n : ℕ} (i : Fin n) : Alg (3 * n) Bool := ask .positive (eB i) (cost_eB_le i)

/-- The half-plane bounds `y` from below. -/
private def isL {n : ℕ} (i : Fin n) : Alg (3 * n) Bool :=
  ask .positive (eneg (eB i)) (cost_eneg_eB_le i)

/-- The half-plane bounds `x` from above. -/
private def isVp {n : ℕ} (i : Fin n) : Alg (3 * n) Bool := do
  let z ← ask .zero (eB i) (cost_eB_le i)
  if z then ask .positive (eA i) (cost_eA_le i) else pure false

/-- The half-plane bounds `x` from below. -/
private def isVm {n : ℕ} (i : Fin n) : Alg (3 * n) Bool := do
  let z ← ask .zero (eB i) (cost_eB_le i)
  if z then ask .positive (eneg (eA i)) (cost_eneg_eA_le i) else pure false

private theorem eval_isU {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isU i).eval (orc x) = decide (0 < x (ib i)) := by
  simp [isU]

private theorem eval_isL {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isL i).eval (orc x) = decide (x (ib i) < 0) := by
  simp [isL]

private theorem eval_isVp {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isVp i).eval (orc x) = decide (x (ib i) = 0 ∧ 0 < x (ia i)) := by
  simp only [isVp, FreeM.eval_bind, eval_ask, testDec_zero, eval_eB]
  by_cases h : x (ib i) = 0 <;> simp [h]

private theorem eval_isVm {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isVm i).eval (orc x) = decide (x (ib i) = 0 ∧ x (ia i) < 0) := by
  simp only [isVm, FreeM.eval_bind, eval_ask, testDec_zero, eval_eB]
  by_cases h : x (ib i) = 0 <;> simp [h]

private theorem countQueries_isVp_le {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isVp i).countQueries (orc x) ≤ 2 := by
  simp only [isVp, FreeM.countQueries_bind, countQueries_ask]
  split <;> simp

private theorem countQueries_isVm_le {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (isVm i).countQueries (orc x) ≤ 2 := by
  simp only [isVm, FreeM.countQueries_bind, countQueries_ask]
  split <;> simp

/-- The abscissa bound `c / a` of a vertical half-plane. -/
private def xbB {n : ℕ} (i : Fin n) : BE (3 * n) KE := ⟨ediv (eC i) (eA i), by simp [KE]⟩

@[simp] private theorem eval_xbB {n : ℕ} (x : Fin (3 * n) → ℝ) (i : Fin n) :
    (xbB i).1.eval x = x (ic i) / x (ia i) := rfl

/-- The whole computation: classify, bound the abscissae, build both envelopes, sweep them,
solve every cell, and name the dimension of the result. -/
private def algF {n : ℕ} (j₀ : Fin (3 * n)) : Alg (3 * n) (HalfPlaneShape (BE (3 * n) KO)) := do
  let us ← filterF isU (List.finRange n)
  let ls ← filterF isL (List.finRange n)
  let vp ← filterF isVp (List.finRange n)
  let vm ← filterF isVm (List.finRange n)
  let xlo ← optMaxF two_KE_le none (vm.map fun i => some (xbB i))
  let xhi ← optMinF two_KE_le none (vp.map fun i => some (xbB i))
  let P ← envelopeF true us
  let L ← envelopeF false ls
  let cs ← walk P L
  let out ← cellsF j₀ xlo xhi cs
  classifyF out.1 out.2

private theorem algF_correct {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ)
    (hnd : ∀ i, ¬ (x (ia i) = 0 ∧ x (ib i) = 0)) :
    (shapeEv x ((algF j₀).eval (orc x))).carrier = commonX x ∧
      ValidShape (shapeEv x ((algF j₀).eval (orc x))) := by
  simp only [algF, FreeM.eval_bind]
  set us := (filterF isU (List.finRange n)).eval (orc x) with hus
  set ls := (filterF isL (List.finRange n)).eval (orc x) with hls
  set vp := (filterF isVp (List.finRange n)).eval (orc x) with hvp
  set vm := (filterF isVm (List.finRange n)).eval (orc x) with hvm
  set xlo := (optMaxF two_KE_le none (vm.map fun i => some (xbB i))).eval (orc x) with hxlo
  set xhi := (optMinF two_KE_le none (vp.map fun i => some (xbB i))).eval (orc x) with hxhi
  set P := (envelopeF true us).eval (orc x) with hP
  set L := (envelopeF false ls).eval (orc x) with hL
  set cs := (walk P L).eval (orc x) with hcs
  set out := (cellsF j₀ xlo xhi cs).eval (orc x) with hout
  have ctx : Ctx x us ls vp vm xlo xhi := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, hnd, fun t => ?_, fun t => ?_,
      fun h => ?_, fun h => ?_⟩
    · simp [hus, eval_filterF, eval_isU]
    · simp [hls, eval_filterF, eval_isL]
    · simp [hvp, eval_filterF, eval_isVp]
    · simp [hvm, eval_filterF, eval_isVm]
    · rw [hxlo, optMaxF_spec]
      simp
    · rw [hxhi, optMinF_spec]
      simp
    · rw [hxlo, optMaxF_none] at h
      rcases hvm0 : vm with _ | ⟨i, l⟩
      · rfl
      · rw [hvm0] at h; simp at h
    · rw [hxhi, optMinF_none] at h
      rcases hvp0 : vp with _ | ⟨i, l⟩
      · rfl
      · rw [hvp0] at h; simp at h
  obtain ⟨hP1, hP2, hP3⟩ := envelopeF_spec true x us
  obtain ⟨hL1, hL2, hL3⟩ := envelopeF_spec false x ls
  rw [← hP] at hP1 hP2 hP3
  rw [← hL] at hL1 hL2 hL3
  have hcells := cells_correct ctx j₀ P L hP1 hL1 hP2 hL2 hP3 hL3
  rw [← hcs, ← hout] at hcells
  obtain ⟨h1, h2⟩ := classifyF_spec x out.1 out.2
  rw [h1, hcells]
  exact ⟨rfl, h2⟩

private theorem length_popF {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (p : Fin n)
    (st : List (Fin n)) :
    ((popF F p st).eval (orc x)).length ≤ st.length := by
  induction st with
  | nil => simp [popF]
  | cons a tl ih =>
    rcases tl with _ | ⟨b, rest⟩
    · simp [popF]
    · simp only [popF, FreeM.eval_bind]
      split
      · simp
      · simp only [List.length_cons] at ih ⊢; omega

private theorem length_scanF {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (ps : List (Fin n)) :
    ∀ st : List (Fin n), ((scanF F st ps).eval (orc x)).length ≤ st.length + ps.length := by
  induction ps with
  | nil => intro st; simp [scanF]
  | cons p ps ih =>
    intro st
    simp only [scanF, FreeM.eval_bind, List.length_cons]
    have h1 := ih (p :: (popF F p st).eval (orc x))
    have h2 := length_popF F x p st
    simp only [List.length_cons] at h1
    omega

private theorem length_envelopeF {n : ℕ} (F : Bool) (x : Fin (3 * n) → ℝ) (items : List (Fin n)) :
    ((envelopeF F items).eval (orc x)).length ≤ items.length + 1 := by
  simp only [envelopeF, FreeM.eval_bind, FreeM.eval_pure, eval_sortF]
  refine (length_mkPieces F _ none).trans ?_
  have h1 := length_scanF F x ((dedupF F none (items.mergeSort fun a b =>
    (lexLE F a b).eval (orc x))).eval (orc x)) []
  have h2 := dedupF_length_le F x (items.mergeSort fun a b => (lexLE F a b).eval (orc x)) none
  rw [List.length_mergeSort] at h2
  simp only [List.length_nil, zero_add] at h1
  omega

private theorem countQueries_algF_le {n : ℕ} (j₀ : Fin (3 * n)) (x : Fin (3 * n) → ℝ) :
    (algF j₀).countQueries (orc x) ≤ 6 * (n * Nat.clog 2 n) + 140 * n + 126 ∧
      ((algF j₀).eval (orc x)).slots ≤ 40 * n + 44 := by
  simp only [algF, FreeM.countQueries_bind, FreeM.eval_bind]
  set us := (filterF isU (List.finRange n)).eval (orc x) with hus
  set ls := (filterF isL (List.finRange n)).eval (orc x) with hls
  set vp := (filterF isVp (List.finRange n)).eval (orc x) with hvp
  set vm := (filterF isVm (List.finRange n)).eval (orc x) with hvm
  set xlo := (optMaxF two_KE_le none (vm.map fun i => some (xbB i))).eval (orc x) with hxlo
  set xhi := (optMinF two_KE_le none (vp.map fun i => some (xbB i))).eval (orc x) with hxhi
  set P := (envelopeF true us).eval (orc x) with hP
  set L := (envelopeF false ls).eval (orc x) with hL
  set cs := (walk P L).eval (orc x) with hcs
  set out := (cellsF j₀ xlo xhi cs).eval (orc x) with hout
  have hlus : us.length ≤ n := by
    rw [hus, eval_filterF]; exact (List.length_filter_le _ _).trans (by simp)
  have hlls : ls.length ≤ n := by
    rw [hls, eval_filterF]; exact (List.length_filter_le _ _).trans (by simp)
  have hlvp : vp.length ≤ n := by
    rw [hvp, eval_filterF]; exact (List.length_filter_le _ _).trans (by simp)
  have hlvm : vm.length ≤ n := by
    rw [hvm, eval_filterF]; exact (List.length_filter_le _ _).trans (by simp)
  have c1 := countQueries_filterF_le x isU 1 (fun i => by simp [isU]) (List.finRange n)
  have c2 := countQueries_filterF_le x isL 1 (fun i => by simp [isL]) (List.finRange n)
  have c3 := countQueries_filterF_le x isVp 2 (countQueries_isVp_le x) (List.finRange n)
  have c4 := countQueries_filterF_le x isVm 2 (countQueries_isVm_le x) (List.finRange n)
  simp only [List.length_finRange] at c1 c2 c3 c4
  have c5 := countQueries_optMaxF_le x two_KE_le (vm.map fun i => some (xbB i)) none
  have c6 := countQueries_optMinF_le x two_KE_le (vp.map fun i => some (xbB i)) none
  simp only [List.length_map] at c5 c6
  have c7 := countQueries_envelopeF_le true x us
  have c8 := countQueries_envelopeF_le false x ls
  have hclog : ∀ m ≤ n, m * Nat.clog 2 m ≤ n * Nat.clog 2 n := fun m hm =>
    Nat.mul_le_mul hm (Nat.clog_mono_right 2 hm)
  have c7' := hclog _ hlus
  have c8' := hclog _ hlls
  have hlP : P.length ≤ n + 1 := (length_envelopeF true x us).trans (by omega)
  have hlL : L.length ≤ n + 1 := (length_envelopeF false x ls).trans (by omega)
  obtain ⟨-, w2, w3, -⟩ := walk_spec x _ P L le_rfl
  rw [← hcs] at w2
  obtain ⟨o1, o2⟩ := cellsF_length j₀ x xlo xhi cs
  rw [← hout] at o1
  have c9 := countQueries_classifyF_le x out.1 out.2
  have s1 := slots_classifyF_le x out.1 out.2
  constructor
  · omega
  · omega

end Algorithm

/-! ## The intersection of the input -/

private theorem commonX_coordinates {n : ℕ} (input : Vector ClosedHalfPlane n) :
    commonX (ClosedHalfPlane.coordinates input) = ClosedHalfPlane.common input := by
  ext z
  simp only [commonX, ClosedHalfPlane.common, mem_iInter, ClosedHalfPlane.carrier,
    ClosedHalfPlane.value, coordinates_ia, coordinates_ib, coordinates_ic, mem_ofPred_eq]

private theorem coordinates_nondeg {n : ℕ} (input : Vector ClosedHalfPlane n) (i : Fin n) :
    ¬ (ClosedHalfPlane.coordinates input (ia i) = 0 ∧
      ClosedHalfPlane.coordinates input (ib i) = 0) := by
  rw [coordinates_ia, coordinates_ib]
  rintro ⟨h1, h2⟩
  exact input[i].normal_ne_zero (Prod.ext h1 h2)

private theorem isValid_of_validShape {n : ℕ} (input : Vector ClosedHalfPlane n)
    (s : HalfPlaneShape ℝ)
    (hv : ValidShape s) (hc : s.carrier = ClosedHalfPlane.common input) : s.IsValid n := by
  cases s with
  | empty => trivial
  | point p => trivial
  | segment p q => exact hv
  | ray p v => exact hv
  | line p v => exact hv
  | polygon ps vs =>
    refine ⟨hv, ?_⟩
    rw [hc]
    exact edges_common_encard_le input

/-- The tree for `n` half-planes, with the constant of the main theorem. -/
private theorem exists_tree (n : ℕ) (hn : 0 < n) :
    ∃ (program : AlgebraicComputationTree.Program (3 * n) 0)
      (labels : HalfPlaneOutput.Labels (3 * n) program),
      ∀ input : Vector ClosedHalfPlane n,
        ∃ (b : Bool) (steps slots : ℕ) (shape : HalfPlaneShape ℝ)
          (run : program.Evaluates (ClosedHalfPlane.coordinates input) Fin.elim0 b steps),
          HalfPlaneOutput.Returns (ClosedHalfPlane.coordinates input) run labels shape slots ∧
            shape.carrier = ClosedHalfPlane.common input ∧ shape.IsValid n ∧
            steps + slots ≤ 150000 * n * (1 + Nat.clog 2 n) := by
  let j₀ : Fin (3 * n) := ⟨0, by omega⟩
  refine ⟨(compileF j₀ (algF j₀) 0).1, (compileF j₀ (algF j₀) 0).2, fun input => ?_⟩
  set x := ClosedHalfPlane.coordinates input with hx
  obtain ⟨b, st, ⟨run, hret⟩, hst⟩ := compileF_spec j₀ x (algF j₀) (Fin.elim0 : Fin 0 → ℝ)
  obtain ⟨hcar, hval⟩ := algF_correct j₀ x (coordinates_nondeg input)
  obtain ⟨hq, hs⟩ := countQueries_algF_le j₀ x
  have hcar' : (shapeEv x ((algF j₀).eval (orc x))).carrier = ClosedHalfPlane.common input := by
    rw [hcar, hx, commonX_coordinates]
  refine ⟨b, st, _, _, run, hret, hcar', isValid_of_validShape input _ hval hcar', ?_⟩
  have hslots : ((algF j₀).eval (orc x)).slots ≤ 84 * n := by omega
  have h1 : 1 ≤ 1 + Nat.clog 2 n := by omega
  have key : st + ((algF j₀).eval (orc x)).slots ≤
      513 * (6 * (n * Nat.clog 2 n) + 140 * n + 126) + 50 * (84 * n) + 1 := by
    simp only [KT, KO] at hst
    nlinarith
  have hn1 : 1 ≤ n := hn
  nlinarith

end HalfPlaneTree

/-- **Planar half-plane intersection in logarithmic work per constraint.** There is a uniform
constant such that, for each positive `n`, one algebraic computation tree computes the common
intersection of every list of `n` proper closed real half-planes. Its selected leaf supplies an
exact shape, including an empty or lower-dimensional intersection; a full-dimensional output
has at most `n` boundary edges. The reached vertices and output coordinate slots together cost
at most `C * n * (1 + ⌈log₂ n⌉)`. -/
public theorem exists_halfPlaneIntersection_nlogn :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ∃ (program : AlgebraicComputationTree.Program (3 * n) 0)
        (labels : HalfPlaneOutput.Labels (3 * n) program),
        ∀ input : Vector ClosedHalfPlane n,
          ∃ (b : Bool) (steps slots : ℕ) (shape : HalfPlaneShape ℝ)
            (run : program.Evaluates (ClosedHalfPlane.coordinates input) Fin.elim0 b steps),
            HalfPlaneOutput.Returns (ClosedHalfPlane.coordinates input) run labels shape slots ∧
              shape.carrier = ClosedHalfPlane.common input ∧ shape.IsValid n ∧
              steps + slots ≤ C * n * (1 + Nat.clog 2 n) :=
  ⟨150000, HalfPlaneTree.exists_tree⟩

end Cslib.Algorithms.Lean.Geometry
