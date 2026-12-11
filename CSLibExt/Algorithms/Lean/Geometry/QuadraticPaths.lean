/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AlgebraicComputationTree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith

/-!
# Quadratic descriptions of algebraic computation paths

Reserve two real coordinates per internal vertex of a path. One may store an arithmetic
result, and the other can certify the inverse of a nonzero operand. All tests refer to a
coordinate or a constant, never to a high-degree expression expanded through the path.
Thus a nonzero check uses a quadratic inverse equation. A square-root instruction specifies
both the square and the nonnegative sign of its result.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Lemma 14.16, pp. 260–261 (statement and proof on p. 261),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The counts here allow explicit guards
on partial arithmetic instructions.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry.AlgebraicComputationTree
namespace QuadraticPaths

open MvPolynomial

/-- **Weak sign or equality constraint of degree at most two.**
For variables indexed by $V$, a constraint is a real polynomial of total degree at most two
with a flag: true requires a nonnegative value, and false requires a zero value.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §14.2, Lemma 14.16, p. 261,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes leaf paths by projected real polynomial constraints of degree two and
discusses eliminating disequalities by extra variables. The representation by equality or weak
nonnegativity alone is defined here; the source also lists disequality and the opposite weak
sign. -/
abbrev Constraint (V : Type*) := Bool × {p : MvPolynomial V ℝ // p.totalDegree ≤ 2}

/-- **Satisfaction of a quadratic path constraint.**
Under an assignment of real numbers to variables, evaluate the indicated polynomial. For a
weak sign constraint its value must be nonnegative; for an equation its value must vanish.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §14.2, Lemma 14.16, p. 261,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes leaf paths by projected real polynomial constraints of degree two and
discusses eliminating disequalities by extra variables. The Boolean-tagged semantics for the
two allowed real comparisons is defined here. -/
@[expose] def Holds {V : Type*} (e : V → ℝ) (c : Constraint V) : Prop :=
  if c.1 then 0 ≤ eval e c.2.val else eval e c.2.val = 0

private abbrev Lin (V : Type*) := {p : MvPolynomial V ℝ // p.totalDegree ≤ 1}
private noncomputable def var {V : Type*} (i : V) : Lin V := ⟨X i, by simp⟩
private noncomputable def lit {V : Type*} (r : ℝ) : Lin V := ⟨C r, by simp⟩

private abbrev quad {V : Type*} (b : Bool) (p : MvPolynomial V ℝ) (h : p.totalDegree ≤ 2) :
    Constraint V := (b, ⟨p, h⟩)

private noncomputable def nz {V : Type*} (p t : Lin V) : Constraint V :=
  quad false (p.val * t.val - 1) ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by have := p.property; have := t.property; omega)) (by simp)))

private theorem nz_iff (a : ℝ) : (∃ t : ℝ, a * t - 1 = 0) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨t, ht⟩ rfl; simp at ht
  · intro h; exact ⟨a⁻¹, by simp [h]⟩

private noncomputable def arith {V : Type*} (op : BinaryOp) (a b z t : Lin V) :
    List (Constraint V) :=
  match op with
  | .add => [quad false (z.val - (a.val + b.val)) ((totalDegree_sub _ _).trans
      (max_le (z.2.trans (by decide)) ((totalDegree_add _ _).trans
        (max_le (a.2.trans (by decide)) (b.2.trans (by decide))))))]
  | .sub => [quad false (z.val - (a.val - b.val)) ((totalDegree_sub _ _).trans
      (max_le (z.2.trans (by decide)) ((totalDegree_sub _ _).trans
        (max_le (a.2.trans (by decide)) (b.2.trans (by decide))))))]
  | .mul => [quad false (z.val - a.val * b.val) ((totalDegree_sub _ _).trans
      (max_le (z.2.trans (by decide)) ((totalDegree_mul _ _).trans (add_le_add a.2 b.2))))]
  | .div => [quad false (z.val * b.val - a.val) ((totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (add_le_add z.2 b.2)) (a.2.trans (by decide)))), nz b t]

private def arithOK (op : BinaryOp) (a b z t : ℝ) : Prop := match op with
  | .add => z = a + b | .sub => z = a - b | .mul => z = a * b
  | .div => z * b = a ∧ b * t - 1 = 0

private theorem arith_spec {V : Type*} (e : V → ℝ) (op : BinaryOp) (a b z t : Lin V) :
    (∀ c ∈ arith op a b z t, Holds e c) ↔
    arithOK op (eval e a.val) (eval e b.val) (eval e z.val) (eval e t.val) := by
  cases op <;> simp [arith, arithOK, nz, Holds, sub_eq_zero]

private theorem arith_exists (op : BinaryOp) (a b z : ℝ) :
    (∃ t, arithOK op a b z t) ↔ op.Evaluates a b z := by
  cases op with
  | add | sub | mul =>
    constructor
    · rintro ⟨_, rfl⟩; constructor
    · intro h; cases h; exact ⟨0, rfl⟩
  | div =>
    constructor
    · rintro ⟨t, h, hinv⟩
      have hb := (nz_iff b).mp ⟨t, hinv⟩
      rw [(eq_div_iff hb).2 h]; exact .div _ _ hb
    · intro h; cases h with
      | div _ _ hb => exact ⟨b⁻¹, div_mul_cancel₀ _ hb, by simp [hb]⟩

private noncomputable def localLine {n m : ℕ} {V : Type*} (a : Fin n ⊕ Fin m → Lin V)
    (z t : Lin V) : Instruction n m → List (Constraint V)
  | .binary op i j => arith op (a i) (a j) z t
  | .constant op r j => arith op (lit r) (a j) z t
  | .sqrt i => [quad false (z.val * z.val - (a i).val) ((totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (add_le_add z.2 z.2)) ((a i).2.trans (by decide)))),
      quad true z.val (z.2.trans (by decide))]

private def lineOK {n m : ℕ} (a : Fin n ⊕ Fin m → ℝ) (z t : ℝ) : Instruction n m → Prop
  | .binary op i j => arithOK op (a i) (a j) z t
  | .constant op r j => arithOK op r (a j) z t
  | .sqrt i => z * z = a i ∧ 0 ≤ z

private theorem line_exists {n m : ℕ} (x : Fin n → ℝ) (r : Fin m → ℝ) (z : ℝ)
    (l : Instruction n m) :
    (∃ t, lineOK (Sum.elim x r) z t l) ↔ l.Evaluates x r z := by
  cases l with
  | binary op i j =>
    change (∃ _, arithOK op _ _ z _) ↔ _
    rw [arith_exists]; exact ⟨.binary, fun h ↦ by cases h; assumption⟩
  | constant op a j =>
    change (∃ _, arithOK op _ _ z _) ↔ _
    rw [arith_exists]; exact ⟨.constant, fun h ↦ by cases h; assumption⟩
  | sqrt i =>
    constructor
    · rintro ⟨_, heq, hz⟩
      have ha : 0 ≤ Sum.elim x r i := heq ▸ mul_self_nonneg z
      have h := (Real.sqrt_eq_iff_mul_self_eq ha hz).2 heq.symm
      exact h ▸ Instruction.Evaluates.sqrt ha
    · intro h; cases h with | sqrt ha => exact ⟨0, Real.mul_self_sqrt ha, Real.sqrt_nonneg _⟩

private noncomputable def sign {V : Type*} (a t : Lin V) (test : SignTest) (yes : Bool) :
    List (Constraint V) :=
  let pos := quad true a.val (a.2.trans (by decide))
  let neg := quad true (-a.val) (by rw [totalDegree_neg]; exact a.2.trans (by decide))
  match test, yes with
  | .positive, true => [pos, nz a t] | .positive, false => [neg]
  | .nonneg, true => [pos] | .nonneg, false => [neg, nz a t]
  | .zero, true => [quad false a.val (a.2.trans (by decide))] | .zero, false => [nz a t]

private def signOK (a t : ℝ) : SignTest → Bool → Prop
  | .positive, true => 0 ≤ a ∧ a * t - 1 = 0 | .positive, false => a ≤ 0
  | .nonneg, true => 0 ≤ a | .nonneg, false => a ≤ 0 ∧ a * t - 1 = 0
  | .zero, true => a = 0 | .zero, false => a * t - 1 = 0

private theorem sign_exists (a : ℝ) (test : SignTest) (b : Bool) :
    (∃ t, signOK a t test b) ↔ (if b then test.Holds a else ¬ test.Holds a) := by
  have hp : SignTest.positive.Holds a ↔ 0 < a := ⟨fun h ↦ by cases h; assumption, .positive⟩
  have hn : SignTest.nonneg.Holds a ↔ 0 ≤ a := ⟨fun h ↦ by cases h; assumption, .nonneg⟩
  have hz : SignTest.zero.Holds a ↔ a = 0 := ⟨fun h ↦ by cases h; assumption, .zero⟩
  cases test <;> cases b <;> simp [signOK, hp, hn, hz, exists_and_left, nz_iff] <;> grind

private def extend {n m : ℕ} {A : Type*} (r : Fin n ⊕ Fin m → A) (z : A) :
    Fin n ⊕ Fin (m + 1) → A := Sum.elim (fun i ↦ r (.inl i)) (Fin.cons z fun i ↦ r (.inr i))

-- A depth bound d provides two auxiliary positions at each level. Branch bits select one
-- of at most 2^d paths. A missing system denotes an empty cell (wrong label or out of fuel).
private noncomputable def compile {V : Type*} {n : ℕ} : (d : ℕ) → {m : ℕ} → Program n m →
    (Fin n ⊕ Fin m → V) → (Fin d → Bool → V) → (Fin d → Bool) → Bool → Option (List (Constraint V))
  | _, _, .leaf b, _, _, _, out => if b = out then some [] else none
  | 0, _, .compute .., _, _, _, _ => none
  | 0, _, .branch .., _, _, _, _ => none
  | d + 1, _, .compute l p, r, slots, bits, out =>
    let head := localLine (var ∘ r) (var (slots 0 false)) (var (slots 0 true)) l
    (compile d p (extend r (slots 0 false)) (Fin.tail slots) (Fin.tail bits) out).map (head ++ ·)
  | d + 1, _, .branch test i yes no, r, slots, bits, out =>
    let head := sign (var (r i)) (var (slots 0 true)) test (bits 0)
    (compile d (if bits 0 then yes else no) r (Fin.tail slots) (Fin.tail bits) out).map (head ++ ·)

private theorem compile_bound {V : Type*} {n : ℕ} (d : ℕ) {m : ℕ} (p : Program n m)
    (r : Fin n ⊕ Fin m → V) (slots : Fin d → Bool → V) (bits : Fin d → Bool) (out : Bool) :
    ∀ cs, compile d p r slots bits out = some cs → cs.length ≤ 2 * d := by
  induction d generalizing m with
  | zero => cases p <;> simp [compile]
  | succ d ih =>
    cases p with
    | leaf b => simp [compile]
    | compute l p =>
      intro cs h
      obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
      have htail := ih _ _ _ _ ls hls
      have hhead : (localLine (var ∘ r) (var (slots 0 false)) (var (slots 0 true)) l).length ≤
          2 := by
        cases l with
        | binary op _ _ => cases op <;> simp [localLine, arith]
        | constant op _ _ => cases op <;> simp [localLine, arith]
        | sqrt _ => simp [localLine]
      simp only [List.length_append]; omega
    | branch test i yes no =>
      intro cs h
      obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
      have htail := ih _ _ _ _ ls hls
      have hhead : (sign (var (r i)) (var (slots 0 true)) test (bits 0)).length ≤ 2 := by
        cases test <;> cases bits 0 <;> simp [sign]
      simp only [List.length_append]; omega

private theorem line_spec {V : Type*} {n m : ℕ} (e : V → ℝ) (a : Fin n ⊕ Fin m → V)
    (z t : V) (l : Instruction n m) :
    (∀ c ∈ localLine (var ∘ a) (var z) (var t) l, Holds e c) ↔ lineOK (e ∘ a) (e z) (e t) l := by
  cases l with
  | binary op i j | constant op i j =>
    rw [localLine, arith_spec]; simp [var, lit, lineOK]
  | sqrt i => simp [localLine, Holds, var, lineOK, sub_eq_zero]

private theorem sign_spec {V : Type*} (e : V → ℝ) (a t : V) (test : SignTest) (b : Bool) :
    (∀ c ∈ sign (var a) (var t) test b, Holds e c) ↔ signOK (e a) (e t) test b := by
  cases test <;> cases b <;> simp [sign, nz, var, signOK, Holds]

private def models {V : Type*} (e : V → ℝ) (o : Option (List (Constraint V))) : Prop :=
  ∃ cs, o = some cs ∧ ∀ c ∈ cs, Holds e c

private theorem models_map {V : Type*} (e : V → ℝ) (ls : List (Constraint V))
    (o : Option (List (Constraint V))) :
    models e (o.map (ls ++ ·)) ↔ (∀ c ∈ ls, Holds e c) ∧ models e o := by
  cases o <;> simp only [models, Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq, false_and, exists_false, and_false, exists_eq_left', List.forall_mem_append]

private theorem extend_agree {V : Type*} {n m : ℕ} (e : V → ℝ) (a : Fin n ⊕ Fin m → V)
    (z : V) (x : Fin n → ℝ) (r : Fin m → ℝ) (ha : e ∘ a = Sum.elim x r) :
    e ∘ extend a z = Sum.elim x (Fin.cons (e z) r) := by
  funext i
  cases i with
  | inl i => exact congrFun ha (.inl i)
  | inr i => exact Fin.cases rfl (fun j ↦ congrFun ha (.inr j)) i

private theorem sound {V : Type*} {n : ℕ} (d : ℕ) {m : ℕ} (p : Program n m)
    (a : Fin n ⊕ Fin m → V) (l : Fin d → Bool → V) (b : Fin d → Bool) (out : Bool)
    (e : V → ℝ) (x : Fin n → ℝ) (r : Fin m → ℝ) (ha : e ∘ a = Sum.elim x r)
    (hs : models e (compile d p a l b out)) : ∃ k ≤ d + 1, p.Evaluates x r out k := by
  induction d generalizing m with
  | zero =>
    cases p with
    | leaf b =>
      have hb : b = out := by by_contra hn; simp [compile, hn, models] at hs
      subst b; exact ⟨1, le_rfl, .leaf ..⟩
    | compute _ _ | branch _ _ _ _ => simp [compile, models] at hs
  | succ d ih =>
    cases p with
    | leaf v =>
      have hv : v = out := by by_contra hn; simp [compile, hn, models] at hs
      subst v; exact ⟨1, by omega, .leaf ..⟩
    | compute op next =>
      obtain ⟨h₁, h₂⟩ := (models_map ..).1 hs
      have h := (line_spec ..).1 h₁
      rw [ha] at h
      have ht := extend_agree e a (l 0 false) x r ha
      obtain ⟨k, hk, run⟩ := ih next _ _ _ _ ht h₂
      exact ⟨k + 1, by omega, .compute ((line_exists ..).1 ⟨_, h⟩) run⟩
    | branch test i yes no =>
      obtain ⟨h₁, h₂⟩ := (models_map ..).1 hs
      have h := (sign_exists _ test (b 0)).1 ⟨_, (sign_spec ..).1 h₁⟩
      rw [show e (a i) = _ from congrFun ha i] at h
      cases hb : b 0 <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h h₂
      · obtain ⟨k, hk, run⟩ := ih no _ _ _ _ ha h₂
        exact ⟨k + 1, by omega, .no h run⟩
      · obtain ⟨k, hk, run⟩ := ih yes _ _ _ _ ha h₂
        exact ⟨k + 1, by omega, .yes h run⟩

private abbrev Values (d : ℕ) := Fin d → Bool → ℝ

private theorem complete {V : Type*} {n m : ℕ} {x : Fin n → ℝ} {r : Fin m → ℝ}
    {p : Program n m} {out : Bool} {k : ℕ} (run : p.Evaluates x r out k) (d : ℕ)
    (hk : k ≤ d + 1) (a : Fin n ⊕ Fin m → V) (l : Fin d → Bool → V) (e : Values d → V → ℝ)
    (ha : ∀ w, e w ∘ a = Sum.elim x r) (hl : ∀ w j b, e w (l j b) = w j b) :
    ∃ bits w, models (e w) (compile d p a l bits out) := by
  have pos {m k : ℕ} {r : Fin m → ℝ} {p : Program n m} {b : Bool} (h : p.Evaluates x r b k) :
      0 < k := by cases h <;> omega
  induction run generalizing d with
  | leaf r b => exact ⟨fun _ ↦ false, fun _ _ ↦ 0, by simp [models, compile]⟩
  | @compute m r op next z b k hop run ih =>
    cases d with
    | zero => have := pos run; omega
    | succ d =>
      obtain ⟨t, ht⟩ := (line_exists ..).2 hop
      let head (b : Bool) := if b then t else z
      let glue (w : Values d) : Values (d + 1) := Fin.cons head w
      have hnew (w : Values d) : e (glue w) ∘ extend a (l 0 false) = Sum.elim x (Fin.cons z r) := by
        rw [extend_agree _ _ _ _ _ (ha _), hl]; rfl
      obtain ⟨bits, w, hw⟩ := ih d (by omega) _ (Fin.tail l) (fun w ↦ e (glue w)) hnew
        (fun w j b ↦ (hl _ _ b).trans (by simp [glue]))
      refine ⟨Fin.cons false bits, glue w, (models_map ..).2 ⟨?_, ?_⟩⟩
      · apply (line_spec ..).2
        rw [ha, hl, hl]; exact ht
      · simpa [Fin.tail_cons] using hw
  | @yes m r test i yes no b k ht run ih =>
    cases d with
    | zero => have := pos run; omega
    | succ d =>
      obtain ⟨t, ht'⟩ := (sign_exists _ test true).2 ht
      let glue (w : Values d) : Values (d + 1) := Fin.cons (fun _ ↦ t) w
      obtain ⟨bits, w, hw⟩ := ih d (by omega) a (Fin.tail l) (fun w ↦ e (glue w))
        (fun _ ↦ ha _) (fun w j b ↦ (hl _ _ b).trans (by simp [glue]))
      refine ⟨Fin.cons true bits, glue w, (models_map ..).2 ⟨?_, ?_⟩⟩
      · apply (sign_spec ..).2
        rw [show e (glue w) (a i) = _ from congrFun (ha _) i, hl]; exact ht'
      · simpa using hw
  | @no m r test i yes no b k ht run ih =>
    cases d with
    | zero => have := pos run; omega
    | succ d =>
      obtain ⟨t, ht'⟩ := (sign_exists _ test false).2 ht
      let glue (w : Values d) : Values (d + 1) := Fin.cons (fun _ ↦ t) w
      obtain ⟨bits, w, hw⟩ := ih d (by omega) a (Fin.tail l) (fun w ↦ e (glue w))
        (fun _ ↦ ha _) (fun w j b ↦ (hl _ _ b).trans (by simp [glue]))
      refine ⟨Fin.cons false bits, glue w, (models_map ..).2 ⟨?_, ?_⟩⟩
      · apply (sign_spec ..).2
        rw [show e (glue w) (a i) = _ from congrFun (ha _) i, hl]; exact ht'
      · simpa using hw

/-- **Quadratic systems for a depth-limited leaf fiber.**
Fix a finite real algebraic computation program on $n$ inputs, starting with no stored results,
a Boolean leaf label, and an internal-step budget $d$. There is a family of at most $2^d$
systems indexed by binary strings of length $d$ (an absent system contributes no points).
Each has at most $2d$ polynomial equations or weak nonnegativity constraints of total degree
at most two in the $n$ inputs and $2d$ real auxiliaries. An input lies in a projected solution
set exactly when a defined run reaches that label within $d+1$ visited vertices, leaf included.
Instructions allow addition, subtraction, multiplication and division of earlier values or of
a real constant by the same binary operations, and principal square root. Division by zero and
negative radicands are undefined. Branches test positivity, nonnegativity or equality to zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §14.2, Lemma 14.16, p. 261,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes leaf paths by projected real polynomial constraints of degree two and
discusses eliminating disequalities by extra variables. The bounds of $2^d$ choices, $2d$
constraints and $2d$ auxiliaries for $d$ visited internal vertices, including division and
principal-root guards, are proved here for this cost convention. -/
theorem exists_quadratic_path_systems {n : ℕ} (p : Program n 0) (d : ℕ) (out : Bool) :
    ∃ F : (Fin d → Bool) → Option (List (Constraint (Fin n ⊕ (Fin d × Bool)))),
      (∀ bits cs, F bits = some cs → cs.length ≤ 2 * d) ∧ ∀ x : Fin n → ℝ,
      (∃ k ≤ d + 1, p.Evaluates x Fin.elim0 out k) ↔
        ∃ (bits : Fin d → Bool) (w : Fin d × Bool → ℝ) (cs : List _), F bits = some cs ∧
          ∀ c ∈ cs, Holds (Sum.elim x w) c := by
  let a : Fin n ⊕ Fin 0 → Fin n ⊕ (Fin d × Bool) := Sum.elim Sum.inl Fin.elim0
  let slots (j : Fin d) (b : Bool) : Fin n ⊕ (Fin d × Bool) := .inr (j, b)
  refine ⟨fun bits ↦ compile d p a slots bits out, fun bits ↦ compile_bound d p a slots bits out,
    fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, run⟩
    obtain ⟨bits, w, hs⟩ := complete run d hk a slots (fun w ↦ Sum.elim x (Function.uncurry w))
      (fun _ ↦ funext fun i ↦ by cases i with | inl _ => rfl | inr j => exact j.elim0)
      (fun _ _ _ ↦ rfl)
    exact ⟨bits, Function.uncurry w, hs⟩
  · rintro ⟨bits, w, hs⟩
    exact sound d p a slots bits out (Sum.elim x w) x Fin.elim0
      (funext fun i ↦ by cases i with | inl _ => rfl | inr j => exact j.elim0) hs

/-- **Quadratic projections for either output of a total computation tree.**
Let a real algebraic computation tree on $n$ inputs halt on every input and visit at most $d+1$
vertices per actual run, counting the leaf. For either chosen output bit, its fiber is a union
of at most $2^d$ projections of systems, each having $2d$ real auxiliary coordinates and at
most $2d$ weak nonnegativity constraints or equations of degree at most two. Nodes compute sums,
differences, products, quotients or principal square roots, or test an available value against
zero by strict positivity, nonnegativity or equality. Division requires a nonzero divisor and
square root a nonnegative argument on reached paths. Unreachable subtrees are unrestricted.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §14.2, Lemma 14.16, p. 261,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes leaf paths by projected real polynomial constraints of degree two and
discusses eliminating disequalities by extra variables. The two-sided output-fiber theorem
with at most $2d$ guarded constraints and $2d$ auxiliaries is proved here for actual vertex
depth, not the draft's arithmetic cost convention. -/
theorem exists_quadratic_fiber {n d : ℕ} (T : AlgebraicComputationTree n)
    (hd : T.complexity ≤ d + 1) (out : Bool) :
    ∃ F : (Fin d → Bool) → Option (List (Constraint (Fin n ⊕ (Fin d × Bool)))),
      (∀ bits cs, F bits = some cs → cs.length ≤ 2 * d) ∧ ∀ x : Fin n → ℝ,
      (∃ k, T.program.Evaluates x Fin.elim0 out k) ↔
        ∃ (bits : Fin d → Bool) (w : Fin d × Bool → ℝ) (cs : List _), F bits = some cs ∧
          ∀ c ∈ cs, Holds (Sum.elim x w) c := by
  obtain ⟨F, hsize, hf⟩ := exists_quadratic_path_systems T.program d out
  refine ⟨F, hsize, fun x ↦ Iff.trans ⟨?_, ?_⟩ (hf x)⟩
  · rintro ⟨k, run⟩
    exact ⟨k, ((T.complexity_spec).2 ⟨x, out, run⟩).trans hd, run⟩
  · rintro ⟨k, _, run⟩; exact ⟨k, run⟩

end QuadraticPaths
end Cslib.Algorithms.Lean.Geometry.AlgebraicComputationTree
