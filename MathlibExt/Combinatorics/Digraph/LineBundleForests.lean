/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Directed cycle-rooted spanning forests with scalar transport

An outgoing choice is an arc label for each source vertex. Each cycle is indexed by its
vertex set, without a distinguished starting point. Conductance and transport are separate:
all selected arcs carry conductance, but each summand uses transport only on its own cycles.
-/
namespace MetaMathlibExt.LabeledDigraph.LineBundle
open Finset Matrix Function
variable {V E L R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- **Directed cycles of a successor function.** The cycles are precisely the minimal
nonempty sets of vertices closed under the chosen successor. This counts a loop as one
cycle and counts a longer cycle just once, not once at each possible starting point.

Source: Kenyon, [*Spanning forests and the vector bundle Laplacian*, §§4.1–4.2 and §7.2, Theorem 6](https://arxiv.org/pdf/1001.4028v3#page=14), for the cycles of oriented cycle-rooted spanning forests. -/
@[expose] public def cycles (f : V → V) : Finset (Finset V) := univ.filter fun C =>
  C.Nonempty ∧ (∀ i ∈ C, f i ∈ C) ∧ ∀ D : Finset V, D ⊆ C → D.Nonempty → (∀ i ∈ D, f i ∈ D) → D = C
private abbrev reaches (f : V → V) (i j : V) := ∃ k : ℕ, f^[k] i = j
omit [Fintype V] [DecidableEq V] in
private lemma reflR (f : V → V) (i : V) : reaches f i i := ⟨0, rfl⟩
omit [Fintype V] [DecidableEq V] in
private lemma nextR (f : V → V) (i : V) : reaches f i (f i) := ⟨1, rfl⟩
omit [Fintype V] [DecidableEq V] in
private lemma transR {f : V → V} {i j k} (a : reaches f i j) (b : reaches f j k) :
    reaches f i k := by
  obtain ⟨s, rfl⟩ := a; obtain ⟨t, rfl⟩ := b; exact ⟨t + s, iterate_add_apply ..⟩
omit [Fintype V] [DecidableEq V] in
private lemma stay {f : V → V} {C : Finset V} (closed : ∀ i ∈ C, f i ∈ C)
    {x y} (hx : x ∈ C) (r : reaches f x y) : y ∈ C := by
  obtain ⟨k, rfl⟩ := r
  induction k with
  | zero => exact hx
  | succ k ih => rw [iterate_succ_apply']; exact closed _ ih

/-- **Orbit characterization of the cycle sets.** A nonempty successor-closed set occurs
exactly when every one of its vertices can reach every other by iterating the successor.
For a finite functional digraph this separates the directed cycle from its attached trees.

Source: Kenyon, [§4.1, pp. 6–7 and §7.2, p. 14](https://arxiv.org/pdf/1001.4028v3#page=6). -/
public theorem mem_cycles (f : V → V) (C : Finset V) : C ∈ cycles f ↔
    C.Nonempty ∧ (∀ i ∈ C, f i ∈ C) ∧ ∀ i ∈ C, ∀ j ∈ C, ∃ k : ℕ, f^[k] i = j := by
  classical
  simp only [cycles, mem_filter, mem_univ, true_and]; constructor
  · rintro ⟨ne, closed, minimal⟩; refine ⟨ne, closed, ?_⟩; intro i hi j hj
    let D := univ.filter (reaches f i)
    have inD (x) : x ∈ D ↔ reaches f i x := by simp [D]
    have eq := minimal D (fun _ h => stay closed hi ((inD _).mp h)) ⟨i, (inD i).mpr (reflR ..)⟩
      (fun x h => (inD _).mpr (transR ((inD _).mp h) (nextR ..)))
    exact (inD j).mp (eq ▸ hj)
  · rintro ⟨ne, closed, all⟩; refine ⟨ne, closed, ?_⟩; rintro D sub ⟨i, hi⟩ cd
    exact Subset.antisymm sub (fun j hj => stay cd hi (all i (sub hi) j hj))

private def pickRows (p : V → V) : Matrix V V R := of fun i j => if p i = j then 1 else 0
private def rows (f : V → V) (d g : V → R) : Matrix V V R :=
  of fun i j => (if i = j then d i else 0) - if f i = j then g i else 0
private def atomRow (f : V → V) (d g : V → R) (S : Finset V) : Matrix V V R :=
  of fun i j => (if i ∈ S then -g i else d i) * (pickRows (R := R) (S.piecewise f id)) i j
private lemma expand_rows (f : V → V) (d g : V → R) :
    (rows f d g).det = ∑ S : Finset V, (atomRow f d g S).det := by
  classical
  let A : Matrix V V R := of fun i j => if f i = j then -g i else 0
  let B : Matrix V V R := diagonal d
  have add : rows f d g = A + B := by
    ext i j; simp [A, B, rows, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [add]; change detRowAlternating.toMultilinearMap (A + B) = _
  apply Eq.trans (detRowAlternating.toMultilinearMap.map_add_univ (fun i => A i) (fun i => B i))
  apply sum_congr rfl; intro S _; change det (of (S.piecewise A B)) = _
  apply congrArg det; ext i j; by_cases m : i ∈ S <;>
    simp [A, B, Matrix.diagonal_apply, atomRow, pickRows, Finset.piecewise, m]
private lemma form_row_det (f : V → V) (d g : V → R) (S : Finset V) : (atomRow f d g S).det =
    (∏ i, if i ∈ S then -g i else d i) * (pickRows (R := R) (S.piecewise f id)).det :=
  det_mul_column ..
-- A proper nonempty choice of transport rows crosses its own boundary. The last
-- transport row before the crossing duplicates the next identity row after scaling.
private lemma pure_terms [Nonempty V] (f : V → V) (all : ∀ i j, reaches f i j) (d g : V → R) :
    (rows f d g).det = (∏ i, d i) + (∏ i, -g i) * (pickRows (R := R) f).det := by
  classical
  rw [expand_rows]
  have proper {S : Finset V} (ne : S ≠ ∅) (nu : S ≠ univ) : (atomRow f d g S).det = 0 := by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨a, ha, out⟩ : ∃ a ∈ S, f a ∉ S := by
      by_contra! no; exact nu (eq_univ_of_forall (fun j => stay no hx (all x j)))
    rw [form_row_det, det_zero_of_row_eq (i := a) (j := f a) (fun eq => out (eq ▸ ha)), mul_zero]
    funext j; simp [pickRows, Finset.piecewise, ha, out]
  have rest := sum_subset (s₁ := ({∅, univ} : Finset (Finset V))) (s₂ := univ)
    (f := fun S => (atomRow f d g S).det) (subset_univ _)
    (fun S _ no => proper (fun eq => no (eq ▸ mem_insert_self ..))
      (fun eq => no (eq ▸ mem_insert_of_mem (mem_singleton_self _))))
  rw [← rest, Finset.sum_pair (show (∅ : Finset V) ≠ univ from Ne.symm univ_nonempty.ne_empty),
    form_row_det, form_row_det]
  have idone : pickRows (R := R) (id : V → V) = 1 := by ext; simp [pickRows, Matrix.one_apply]
  simp [idone]
-- At unit transport the constant section is killed. This determines the sign of the
-- all-transport term without dividing by anything in the coefficient ring.
private lemma cyclic_det [Nonempty V] (f : V → V) (all : ∀ i j, reaches f i j) (d g : V → R) :
    (rows f d g).det = (∏ i, d i) - ∏ i, g i := by
  classical
  have z : (rows f (fun _ => (1 : R)) (fun _ => 1)).det = 0 := by
    apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := fun _ => (1 : R))
      (i := Classical.arbitrary V) _ (one_mem _)
    ext i; simp [rows, mulVec, dotProduct, sum_sub_distrib]
  rw [pure_terms f all] at z; simp only [prod_const_one] at z
  have sign : (∏ _i : V, (-1 : R)) * (pickRows (R := R) f).det = -1 := eq_neg_of_add_eq_zero_right z
  rw [pure_terms f all]; simp_rw [← neg_one_mul (g _)]
  rw [prod_mul_distrib, mul_right_comm _ (∏ i, g i), sign]; ring

-- Predecessor sets grow along arrows. Equal sets describe a strongly connected component.
private noncomputable def key (f : V → V) (x : V) : LinearExtension (Set V) :=
  toLinearExtension {z | reaches f z x}
omit [Fintype V] [DecidableEq V] in
private lemma key_le {f : V → V} {x y} (r : reaches f x y) : key f x ≤ key f y :=
  toLinearExtension.monotone (fun _ h => transR h r)
omit [Fintype V] [DecidableEq V] in
private lemma key_eq {f : V → V} {x y} : key f x = key f y ↔ reaches f x y ∧ reaches f y x := by
  constructor
  · intro eq; change {z | reaches f z x} = {z | reaches f z y} at eq
    exact ⟨(Set.ext_iff.mp eq x).mp (reflR ..), (Set.ext_iff.mp eq y).mpr (reflR ..)⟩
  · exact fun ⟨p, q⟩ => le_antisymm (key_le p) (key_le q)
private noncomputable def members (f : V → V) (s : LinearExtension (Set V)) :=
  univ.filter fun x => key f x = s
private def live (f : V → V) (s : LinearExtension (Set V)) : Prop :=
  ∃ x, key f x = s ∧ key f (f x) = s
omit [Fintype V] [DecidableEq V] in
private lemma internal {f : V → V} {s} (active : live f s) {x} (hx : key f x = s) :
    key f (f x) = s := by
  obtain ⟨u, hu, hfu⟩ := active; rcases eq_or_ne x u with rfl | ne
  · exact hfu
  obtain ⟨k, go⟩ := (key_eq.mp (hx.trans hu.symm)).1
  cases k with
  | zero => exact (ne go).elim
  | succ k =>
    have up := key_le (show reaches f (f x) u from ⟨k, go⟩); rw [hu] at up
    exact le_antisymm up (hx ▸ key_le (nextR f x))
private abbrev Fiber (f : V → V) (s : LinearExtension (Set V)) := {x : V // key f x = s}
private def insideMap (f : V → V) {s} (hs : live f s) (x : Fiber f s) : Fiber f s :=
  ⟨f x.val, internal hs x.prop⟩
omit [Fintype V] [DecidableEq V] in
private lemma inside_reach (f : V → V) {s} (hs : live f s) (x y : Fiber f s) :
    reaches (insideMap f hs) x y := by
  obtain ⟨k, walk⟩ := (key_eq.mp (x.prop.trans y.prop.symm)).1
  have coe (k) : ((insideMap f hs)^[k] x).val = f^[k] x.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg f ih
  exact ⟨k, Subtype.ext ((coe k).trans walk)⟩
omit [Fintype V] in
private lemma block_tri (f : V → V) (d g : V → R) : (rows f d g).BlockTriangular (key f) := by
  intro i j bad; have ne : i ≠ j := fun eq => (lt_irrefl (key f j)) (eq ▸ bad)
  have nf : f i ≠ j := fun eq => (not_lt_of_ge (key_le (nextR f i))) (eq.symm ▸ bad)
  simp [rows, ne, nf]
omit [DecidableEq V] in
private lemma prod_members (f : V → V) (s : LinearExtension (Set V)) (g : V → R) :
    (∏ j : Fiber f s, g j.val) = ∏ j ∈ members f s, g j := by
  classical exact (Finset.prod_subtype (members f s) (fun _ => by simp [members]) g).symm
open Classical in
private lemma block_eval (f : V → V) (d g : V → R) (s : LinearExtension (Set V)) :
    ((rows f d g).toSquareBlock (key f) s).det = if live f s then
      (∏ j ∈ members f s, d j) - ∏ j ∈ members f s, g j else ∏ j ∈ members f s, d j := by
  classical
  split_ifs with hs
  · have ne : Nonempty (Fiber f s) := ⟨⟨hs.choose, hs.choose_spec.1⟩⟩
    have same : (rows f d g).toSquareBlock (key f) s =
        rows (insideMap f hs) (fun i => d i.val) (fun i => g i.val) := by
      ext i j
      change (if i.val = j.val then d i.val else 0) - (if f i.val = j.val then g i.val else 0) = _
      simp only [rows, Matrix.of_apply, Subtype.ext_iff, insideMap]
    rw [same, cyclic_det _ (inside_reach f hs), prod_members, prod_members]
  · have same : (rows f d g).toSquareBlock (key f) s = diagonal (fun i : Fiber f s => d i.val) := by
      ext i j
      have no : f i.val ≠ j.val := fun eq => hs ⟨i.val, i.prop, (congrArg (key f) eq).trans j.prop⟩
      change (if i.val = j.val then d i.val else 0) - (if f i.val = j.val then g i.val else 0) = _
      simp [no, diagonal_apply, Subtype.ext_iff]
    rw [same, det_diagonal, prod_members]
private lemma live_members (f : V → V) {s} (hs : live f s) : members f s ∈ cycles f := by
  classical
  rw [mem_cycles]; simp only [members, mem_filter, mem_univ, true_and]
  refine ⟨⟨hs.choose, mem_filter.mpr ⟨mem_univ _, hs.choose_spec.1⟩⟩,
    fun _ hx => internal hs hx, ?_⟩
  intro x hx y hy; exact (key_eq.mp (hx.trans hy.symm)).1
open Classical in
private lemma classes (f : V → V) :
    (((univ.image (key f)).filter (live f)).image (members f)) = cycles f := by
  classical
  ext C; constructor
  · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.mp h; exact live_members f (mem_filter.mp hs).2
  · intro hC; obtain ⟨⟨x, hx⟩, stable, all⟩ := (mem_cycles f C).mp hC
    have eq : members f (key f x) = C := by
      ext y; simp only [members, mem_filter, mem_univ, true_and, key_eq]
      exact ⟨fun k => stay stable hx k.2, fun hy => ⟨all _ hy _ hx, all _ hx _ hy⟩⟩
    have active : live f (key f x) := ⟨x, rfl, key_eq.mpr ⟨all _ (stable _ hx) _ hx, nextR ..⟩⟩
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), active⟩, eq⟩
omit [DecidableEq V] in
private lemma inject_members (f : V → V) :
    Set.InjOn (members f) (↑(univ.image (key f)) : Set (LinearExtension (Set V))) := by
  classical
  intro a ha b _ eq; obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  have hx : x ∈ members f (key f x) := by simp [members]
  rw [eq] at hx; exact (mem_filter.mp hx).2

/-- **Functional digraph determinant.** The matrix whose row at $i$ is the $i$-unit row
minus $g_i$ times the $f(i)$-unit row has determinant equal to the product, over the
successor cycles, of one minus their transport product. A transient edge weight does not
enter this determinant. The identity holds over any commutative ring.

Source: Kenyon, [§§4.2 and 7.2, Theorem 6](https://arxiv.org/pdf/1001.4028v3#page=14), for the single-configuration factor in the directed formula. -/
public theorem functional_det (f : V → V) (g : V → R) :
    (of fun i j => (if i = j then (1 : R) else 0) - if f i = j then g i else 0).det =
      ∏ C ∈ cycles f, (1 - ∏ i ∈ C, g i) := by
  classical
  change (rows f (fun _ => 1) g).det = _; rw [(block_tri ..).det]
  simp_rw [block_eval, prod_const_one]
  rw [← prod_filter, ← classes f, prod_image]
  exact fun _ ha _ hb => inject_members f (mem_filter.mp ha).1 (mem_filter.mp hb).1

/-- **An outgoing arc choice.** Choose a concrete outgoing arc for every vertex. Iteration
of its targets gives trees pointing toward directed cycles. Parallel arc labels are distinct
choices, even when their targets coincide. A vertex with no outgoing arc permits no choice.

Source: Kenyon, [§4.2, p. 7 and §7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14), for oriented cycle-rooted spanning forests. -/
public abbrev Choice (G : LabeledDigraph V E L) := (i : V) → {e : E // G.src e = i}

/-- **Directed line-bundle Laplacian in outgoing row convention.** An arc from $i$ to $j$
adds its conductance to diagonal entry $ii$ and subtracts conductance times transport at
entry $ij$. Thus the transport is the scalar carrying a value at the target back into the
source's fiber. At a loop both contributions belong to the same entry.

Source: Kenyon, [§7.2, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14), for directed semiconductances and the operator. -/
@[expose] public def laplacian [Fintype E] (G : LabeledDigraph V E L) (c t : E → R) :
    Matrix V V R :=
  of fun i j => ∑ e : {e : E // G.src e = i}, c e.val *
    ((if i = j then 1 else 0) - if G.tgt e.val = j then t e.val else 0)

/-- **Holonomy weight of an oriented cycle-rooted spanning forest.** All selected arcs
contribute their conductance, but only cycle arcs contribute transport. Each directed cycle
contributes one minus its transport product. No root mark or choice of a starting point on
a cycle is included.

Source: Forman's directed theorem as stated by Kenyon, [§7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14). -/
@[expose] public def term (G : LabeledDigraph V E L) (c t : E → R) (q : Choice G) : R :=
  (∏ i, c (q i).val) * ∏ C ∈ cycles (fun i => G.tgt (q i).val), (1 - ∏ i ∈ C, t (q i).val)

private lemma row_family (J : V → Type*) [∀ i, Fintype (J i)] (a : ∀ i, J i → V)
    (c t : ∀ i, J i → R) :
    (of fun i j => ∑ e : J i, c i e * ((if i = j then 1 else 0) -
      if a i e = j then t i e else 0)).det =
      ∑ q : ∀ i, J i, (∏ i, c i (q i)) *
        ∏ C ∈ cycles (fun i => a i (q i)), (1 - ∏ i ∈ C, t i (q i)) := by
  classical
  let line (i : V) (e : J i) (j : V) :=
    c i e * ((if i = j then (1 : R) else 0) - if a i e = j then t i e else 0)
  have same : (of fun i j => ∑ e : J i, line i e j) = of (fun i => ∑ e : J i, line i e) := by
    ext; simp
  change (of fun i j => ∑ e : J i, line i e j).det = _; rw [same]
  apply Eq.trans (detRowAlternating.toMultilinearMap.map_sum line); apply sum_congr rfl; intro q _
  let M := rows (fun i => a i (q i)) (fun _ => (1 : R)) (fun i => t i (q i))
  change (of fun i j => c i (q i) * M i j).det = _; rw [det_mul_column]
  exact congrArg (_ * ·) (functional_det ..)

/-- **Directed Forman–Kenyon matrix-tree theorem.** The determinant of the outgoing
line-bundle Laplacian is the sum of the holonomy weights over oriented cycle-rooted spanning
forests. This finite polynomial identity applies to disconnected graphs, parallel arcs,
loops, zero weights and arbitrary scalar transports over a commutative ring. For a genuine
line connection, the scalar on an arc is transport from its target to its source; its
product on a cycle is the inverse of holonomy taken along the outgoing arrows. A transport
on a branch of one choice can still affect another choice where that arc lies on a cycle.

Source: R. Forman (1993), *Determinants of Laplacians on graphs*, as credited by R. Kenyon,
[*Spanning forests and the vector bundle Laplacian*, §7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14).
Kenyon uses a line connection and directional conductances. The commutative-ring identity
with arbitrary scalar labels is proved here. -/
public theorem directed [Fintype E] (G : LabeledDigraph V E L) (c t : E → R) :
    (laplacian G c t).det = ∑ q : Choice G, term G c t q :=
  row_family (fun i => {e : E // G.src e = i}) (fun _ e => G.tgt e.val)
    (fun _ e => c e.val) (fun _ e => t e.val)

/-- **Only cycle transport products affect the determinant.** For each choice of one
outgoing arc per vertex, compare the two sets of labels on every cycle of that choice.
If all these products agree, the two Laplacians have the same determinant. In particular,
labels on arcs that occur on no chosen cycle can be changed arbitrarily.

Source: derived from the cycle factors in Kenyon, [§7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14). -/
public theorem det_congr_cycle_products [Fintype E] (G : LabeledDigraph V E L) (c t u : E → R)
    (h : ∀ (q : Choice G) C, C ∈ cycles (fun i => G.tgt (q i).val) →
      ∏ i ∈ C, t (q i).val = ∏ i ∈ C, u (q i).val) :
    (laplacian G c t).det = (laplacian G c u).det := by
  rw [directed, directed]; apply sum_congr rfl; intro q _
  unfold term; congr 1; apply prod_congr rfl; intro C hC; rw [h q C hC]

/-- **The twisted Laplacian acting on a section.** At a source vertex one sums the weighted
differences of the local value and the transported target values. This is a row, not a
column, conservation convention.

Source: Kenyon, [§7.2, displayed directed Laplacian before Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14). -/
public theorem apply_section [Fintype E] (G : LabeledDigraph V E L) (c t : E → R)
    (v : V → R) (i : V) :
    (laplacian G c t *ᵥ v) i =
      ∑ e : {e : E // G.src e = i}, c e.val * (v i - t e.val * v (G.tgt e.val)) := by
  simp only [mulVec, dotProduct, laplacian, of_apply, sum_mul, sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl; intro e _
  simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, sum_sub_distrib]; simp [ite_mul]

private lemma cycle_prod {M : Type*} [CommMonoid M] {f : V → V} {C} (hc : C ∈ cycles f)
    (u : V → M) :
    ∏ i ∈ C, u (f i) = ∏ i ∈ C, u i := by
  classical
  obtain ⟨_, stable, all⟩ := (mem_cycles f C).mp hc
  let F (i : C) : C := ⟨f i.val, stable _ i.prop⟩
  have onto : Surjective F := by
    intro i; obtain ⟨k, hk⟩ := all (f i.val) (stable _ i.prop) i.val i.prop
    refine ⟨⟨f^[k] i.val, stay stable i.prop ⟨k, rfl⟩⟩, Subtype.ext ?_⟩
    exact (f.iterate_succ_apply' k i.val).symm.trans hk
  let e := Equiv.ofBijective F (Finite.surjective_iff_bijective.mp onto)
  rw [← prod_coe_sort C (fun i => u (f i)), ← prod_coe_sort C u]
  exact Fintype.prod_equiv e (fun i : C => u (f i.val)) (fun i : C => u i.val) (fun _ => rfl)

/-- **Gauge invariance, term by term.** A change of frame by a unit $u_i$ at each vertex
replaces $t_e$ by $u_{src(e)}t_eu_{tgt(e)}^{-1}$. On a directed cycle the source and target
frame products cancel. Every forest's weight is therefore unchanged, not just their sum.

Source: Kenyon, [§3, pp. 5–6 and §4.2, p. 7](https://arxiv.org/pdf/1001.4028v3#page=6), for gauge transformations and monodromy. -/
public theorem gauge_term (G : LabeledDigraph V E L) (c t : E → R) (u : V → Rˣ) (q : Choice G) :
    term G c (fun e => (u (G.src e) : R) * t e * (↑(u (G.tgt e))⁻¹ : R)) q = term G c t q := by
  unfold term; congr 1; apply prod_congr rfl; intro C hc; congr 1
  simp_rw [(q _).prop]; rw [prod_mul_distrib, prod_mul_distrib, mul_right_comm]
  rw [cycle_prod hc (fun i => (↑(u i)⁻¹ : R)), ← prod_mul_distrib]; simp

/-- **Gauge conjugacy of the directed operator.** Changing the local frames conjugates the
Laplacian by the corresponding diagonal matrices, so the cancellation has a matrix-level
form as well as a cycle-product form.

Source: Kenyon, [§3, pp. 5–6](https://arxiv.org/pdf/1001.4028v3#page=5), for connection gauges. -/
public theorem gauge_matrix [Fintype E] (G : LabeledDigraph V E L) (c t : E → R) (u : V → Rˣ) :
    laplacian G c (fun e => (u (G.src e) : R) * t e * (↑(u (G.tgt e))⁻¹ : R)) =
      diagonal (fun i => (u i : R)) * laplacian G c t * diagonal (fun i => (↑(u i)⁻¹ : R)) := by
  ext i j
  simp only [laplacian, of_apply, diagonal_mul, mul_diagonal, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro e _; rw [e.prop]
  by_cases eq : i = j <;> by_cases dest : G.tgt e.val = j <;> simp_all <;> ring_nf <;>
    simp [mul_assoc, mul_left_comm, mul_comm]; ring

private lemma cycles_disjoint {f : V → V} {C D} (hc : C ∈ cycles f) (hd : D ∈ cycles f)
    {i} (hC : i ∈ C) (hD : i ∈ D) : C = D := by
  obtain ⟨_, cs, ca⟩ := (mem_cycles ..).mp hc; obtain ⟨_, ds, da⟩ := (mem_cycles ..).mp hd
  exact Subset.antisymm (fun j hj => stay ds hD (ca _ hC _ hj))
    (fun j hj => stay cs hC (da _ hD _ hj))
omit [Fintype V] [DecidableEq V] in
private lemma compare_iter {f : V → V} {x y z} (hy : reaches f x y) (hz : reaches f x z) :
    reaches f y z ∨ reaches f z y := by
  obtain ⟨n, rfl⟩ := hy; obtain ⟨m, rfl⟩ := hz
  rcases le_total n m with le | le
  · exact Or.inl ⟨m - n, by rw [← iterate_add_apply, Nat.sub_add_cancel le]⟩
  · exact Or.inr ⟨n - m, by rw [← iterate_add_apply, Nat.sub_add_cancel le]⟩

/-- **Unique eventual cycle.** From any vertex, following the selected outgoing arc
reaches exactly one of the cycle sets. Thus each outgoing choice really is cycle-rooted;
there is no implicit requirement that the successor function itself be a permutation.

Source: Kenyon, [§4.1, pp. 6–7 and §7.2, p. 14](https://arxiv.org/pdf/1001.4028v3#page=6), for the trees directed toward the cycle in an oriented CRSF. -/
public theorem eventual (f : V → V) (x : V) :
    ∃! C : Finset V, C ∈ cycles f ∧ ∃ k : ℕ, f^[k] x ∈ C := by
  classical
  let orb := univ.filter (reaches f x)
  let U := orb.powerset.filter (fun C => C.Nonempty ∧ ∀ i ∈ C, f i ∈ C)
  have valid : orb ∈ U := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, ⟨x, mem_filter.mpr ⟨mem_univ _, reflR ..⟩⟩,
      fun i h => mem_filter.mpr ⟨mem_univ _, transR (mem_filter.mp h).2 (nextR ..)⟩⟩
  obtain ⟨C, hc, small⟩ := U.exists_min_image Finset.card ⟨orb, valid⟩
  obtain ⟨sub, ne, stable⟩ := mem_filter.mp hc; have subO := mem_powerset.mp sub
  have cy : C ∈ cycles f := mem_filter.mpr ⟨mem_univ _, ne, stable,
    fun D subset nd sd => eq_of_subset_of_card_le subset
      (small _ (mem_filter.mpr ⟨mem_powerset.mpr (subset.trans subO), nd, sd⟩))⟩
  obtain ⟨i, hi⟩ := ne; obtain ⟨k, hk⟩ := (mem_filter.mp (subO hi)).2
  refine ⟨C, ⟨cy, k, hk ▸ hi⟩, ?_⟩; rintro D ⟨cyD, l, hl⟩
  rcases compare_iter (f := f) (x := x) ⟨k, hk⟩ ⟨l, rfl⟩ with p | p
  · exact cycles_disjoint cyD cy hl (stay stable hi p)
  · exact cycles_disjoint cyD cy (stay ((mem_cycles ..).mp cyD).2.1 hl p) hi

/-- **Dirichlet outgoing choices.** Only the vertices in the retained interior choose an
outgoing arc. An arc that goes to a boundary vertex terminates a branch, and must still
contribute its conductance even though its target column is removed.

Source: Kenyon, [§8, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=14), for essential cycle-rooted spanning forests with boundary. -/
public abbrev InteriorChoice (G : LabeledDigraph V E L) (I : Finset V) :=
  (i : I) → {e : E // G.src e = i.val}
/-- **Successor inside a Dirichlet domain.** Follow the chosen arc if its head is in the
interior. Otherwise hold at its source, recording that the next arc exits. This holding step
is only for classifying the walk: it does not give an extra arc or an extra cycle weight.

Source: Kenyon, [§8, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=14), for branches ending on the boundary. -/
@[expose] public def stoppedNext (G : LabeledDigraph V E L) {I : Finset V} (q : InteriorChoice G I)
    (i : I) : I :=
  if dest : G.tgt (q i).val ∈ I then ⟨_, dest⟩ else i

/-- **Interior cycles of a Dirichlet choice.** Ignore paths that terminate at a boundary
vertex; retain precisely the directed cycles wholly inside the interior. In particular, a
step to the boundary is not counted as a loop.

Source: Kenyon, [§8, Theorem 7, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=15), for the cycles of an essential CRSF. -/
@[expose] public def interiorCycles (G : LabeledDigraph V E L) {I : Finset V}
    (q : InteriorChoice G I) : Finset (Finset I) :=
  (cycles (stoppedNext G q)).filter fun C => ∀ i ∈ C, G.tgt (q i).val ∈ I

omit [Fintype V] in
/-- **Directed Dirichlet line-bundle determinant.** For a principal minor, choose one
outgoing arc at each retained vertex. All its conductances appear, while only cycles that
avoid the boundary receive a monodromy factor. Boundary-rooted tree components contribute
no such factor. This includes an empty interior, giving determinant one.

Source: Kenyon, [§7.2, Theorem 6 and §8, Theorem 7, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=14). Section 8 states the boundary result in the reciprocal setting; this is the outgoing directed form. -/
public theorem dirichlet [Fintype E] (G : LabeledDigraph V E L) (I : Finset V) (c t : E → R) :
    ((laplacian G c t).submatrix (fun i : I => i.val) (fun i : I => i.val)).det =
    ∑ q : InteriorChoice G I, (∏ i, c (q i).val) *
      ∏ C ∈ interiorCycles G q, (1 - ∏ i ∈ C, t (q i).val) := by
  classical
  let J (i : I) := {e : E // G.src e = i.val}
  let a (i : I) (e : J i) : I := if dest : G.tgt e.val ∈ I then ⟨_, dest⟩ else i
  let g (i : I) (e : J i) : R := if G.tgt e.val ∈ I then t e.val else 0
  have eq : (laplacian G c t).submatrix (fun i : I => i.val) (fun i : I => i.val) =
      of (fun i j => ∑ e : J i, c e.val * ((if i = j then 1 else 0) -
        if a i e = j then g i e else 0)) := by
    ext i j; apply sum_congr rfl; intro e _
    change c e.val * ((if i.val = j.val then 1 else 0) -
      (if G.tgt e.val = j.val then t e.val else 0)) =
      c e.val * ((if i = j then 1 else 0) - (if a i e = j then g i e else 0))
    by_cases dest : G.tgt e.val ∈ I
    · simp only [a, g, dite_eq_left dest, ite_eq_left dest, Subtype.ext_iff]
    · have no : G.tgt e.val ≠ j.val := fun eq => dest (eq ▸ j.prop)
      simp only [a, g, dite_eq_right dest, ite_eq_right dest, ite_eq_right no, ite_self,
        Subtype.ext_iff]
  rw [eq, row_family]; apply sum_congr rfl; intro q _; congr 1
  change (∏ C ∈ cycles (stoppedNext G q), (1 - ∏ i ∈ C, g i (q i))) = _
  unfold interiorCycles; rw [prod_filter]; apply prod_congr rfl; intro C _
  split_ifs with stable
  · congr 1; apply prod_congr rfl; intro i hi; simp [g, stable i hi]
  · push Not at stable; obtain ⟨i, hi, out⟩ := stable
    rw [prod_eq_zero hi (show g i (q i) = 0 by simp [g, out]), sub_zero]

omit [Fintype V] in
/-- **No interior cycle exactly when every branch exits.** Starting from each retained
vertex and following the selected arcs, one eventually arrives at a vertex whose outgoing
arc has its head on the boundary. This condition is equivalent to the absence of internal
cycles in the Dirichlet expansion, including when the interior is empty.

Source: Kenyon, [§8, Theorem 7, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=15), for the boundary-rooted forest condition. -/
public theorem exit_criterion (G : LabeledDigraph V E L) {I : Finset V} (q : InteriorChoice G I) :
    interiorCycles G q = ∅ ↔ ∀ i : I, ∃ k : ℕ, G.tgt (q ((stoppedNext G q)^[k] i)).val ∉ I := by
  classical
  let f := stoppedNext G q
  constructor
  · intro empty i; obtain ⟨C, ⟨cy, hit⟩, _⟩ := eventual f i
    obtain ⟨k, hk⟩ := hit; have no : C ∉ interiorCycles G q := by rw [empty]; simp
    have bad : ¬ ∀ j ∈ C, G.tgt (q j).val ∈ I := fun stable => no (mem_filter.mpr ⟨cy, stable⟩)
    push Not at bad; obtain ⟨j, hj, out⟩ := bad
    obtain ⟨m, hm⟩ := (mem_cycles f C).mp cy |>.2.2 _ hk _ hj
    exact ⟨m + k, by change G.tgt (q (f^[m + k] i)).val ∉ I; rw [iterate_add_apply, hm]; exact out⟩
  · intro leave; apply eq_empty_iff_forall_notMem.mpr; intro C hC
    obtain ⟨cy, good⟩ := mem_filter.mp hC; obtain ⟨⟨i, hi⟩, stable, _⟩ := (mem_cycles f C).mp cy
    obtain ⟨k, out⟩ := leave i; exact out (good _ (stay stable hi ⟨k, rfl⟩))

omit [Fintype V] in
/-- **Trivial transports isolate the rooted forests.** In a Dirichlet minor with all
transports one, every configuration containing an interior cycle has zero weight. The
remaining sum is the ordinary outgoing forest sum directed toward the boundary. Unlike
this specialization, nontrivial transports permit cycle-rooted components to contribute.

Source: Kenyon, [§8, Theorem 7 and its matrix-tree specialization, pp. 14–15](https://arxiv.org/pdf/1001.4028v3#page=15). -/
public theorem trivial_dirichlet [Fintype E] (G : LabeledDigraph V E L) (I : Finset V) (c : E → R) :
    ((laplacian G c (fun _ => 1)).submatrix (fun i : I => i.val) (fun i : I => i.val)).det =
      ∑ q : InteriorChoice G I, if interiorCycles G q = ∅ then ∏ i, c (q i).val else 0 := by
  rw [dirichlet]; apply sum_congr rfl; intro q _; by_cases empty : interiorCycles G q=∅
  · simp [empty]
  · obtain ⟨C, mem⟩ := nonempty_iff_ne_empty.mpr empty
    simp only [prod_const_one, sub_self, ite_eq_right empty]
    rw [prod_eq_zero mem rfl, mul_zero]

/-- **Signed cycle-rooted forest determinant.** With transports $+1$ or $-1$, choices that
have a positive cycle vanish. Each remaining choice contributes its conductance product
times two for every directed cycle. The sign of an arc off the cycles is irrelevant.

Source: Kenyon, [§7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14), specialized to order-two transports. -/
public theorem signed [Fintype E] (G : LabeledDigraph V E L) (c : E → R) (s : E → Bool) :
    (laplacian G c (fun e => if s e then -1 else 1)).det = ∑ q : Choice G,
      if ∀ C ∈ cycles (fun i => G.tgt (q i).val), Odd (C.filter (fun i => s (q i).val)).card
      then (∏ i, c (q i).val) * 2 ^ (cycles (fun i => G.tgt (q i).val)).card else 0 := by
  classical
  rw [directed]; apply sum_congr rfl; intro q _
  let X := cycles (fun i => G.tgt (q i).val)
  let k (C : Finset V) := (C.filter (fun i => s (q i).val)).card
  have mon (C : Finset V) : (∏ i ∈ C, if s (q i).val then (-1 : R) else 1) = (-1) ^ k C := by
    rw [← Finset.prod_filter, prod_const]
  unfold term; simp_rw [mon]
  change _ * (∏ C ∈ X, (1 - (-1 : R) ^ k C)) = if ∀ C ∈ X, Odd (k C) then _ else 0
  split_ifs with negs
  · congr 1
    calc _ = ∏ _C ∈ X, (2 : R) := by
           apply prod_congr rfl; intro C hC; rw [(negs C hC).neg_one_pow]; ring
         _ = _ := prod_const _
  · push Not at negs; obtain ⟨C, hC, even⟩ := negs
    rw [prod_eq_zero hC (show 1 - (-1 : R) ^ k C = 0 by rw [even.neg_one_pow, sub_self]), mul_zero]

/-- **Invertibility witness for positive conductances and signed transports.** Over the
reals, if every arc conductance is strictly positive, the signed directed Laplacian has
positive determinant precisely when there is an outgoing choice for which every eventual
cycle contains an odd number of negative arcs. The criterion also covers the empty graph.

Source: Kenyon, [§7.2, Theorem 6, p. 14](https://arxiv.org/pdf/1001.4028v3#page=14), via nonnegative signed summands. -/
public theorem signed_positive [Fintype E] (G : LabeledDigraph V E L) (c : E → ℝ)
    (pos : ∀ e, 0 < c e) (s : E → Bool) :
    0 < (laplacian G c (fun e => if s e then -1 else 1)).det ↔
      ∃ q : Choice G, ∀ C ∈ cycles (fun i => G.tgt (q i).val),
        Odd (C.filter (fun i => s (q i).val)).card := by
  classical
  rw [signed]
  let good (q : Choice G) := ∀ C ∈ cycles (fun i => G.tgt (q i).val),
    Odd (C.filter fun i => s (q i).val).card
  let wt (q : Choice G) := (∏ i, c (q i).val) * (2 : ℝ) ^ (cycles (fun i => G.tgt (q i).val)).card
  have strict (q : Choice G) : 0 < wt q :=
    mul_pos (Finset.prod_pos (fun _ _ => pos _)) (pow_pos (by norm_num) _)
  change 0 < ∑ q : Choice G, (if good q then wt q else 0) ↔ ∃ q, good q
  constructor
  · intro positive; by_contra! none; simp [none] at positive
  · rintro ⟨q, ok⟩; rw [← sum_filter]
    exact Finset.sum_pos (fun q _ => strict q) ⟨q, mem_filter.mpr ⟨mem_univ _, ok⟩⟩

private lemma full_cycle [Nonempty V] {f : V → V} (all : ∀ i j, reaches f i j) :
    cycles f = {univ} := by
  ext C; rw [mem_singleton, mem_cycles]; constructor
  · rintro ⟨⟨i, hi⟩, stable, _⟩; exact eq_univ_of_forall (fun j => stay stable hi (all i j))
  · rintro rfl; exact ⟨univ_nonempty, fun _ _ => mem_univ _, fun i _ j _ => all i j⟩
omit [Fintype V] [DecidableEq V] in
private lemma rev_orbit (p : Equiv.Perm V) (all : ∀ i j, reaches p i j) :
    ∀ i j, reaches p.symm i j := by
  intro i j; obtain ⟨k, hk⟩ := all j i; refine ⟨k, ?_⟩; rw [← hk]; clear hk; induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply', p.symm_apply_apply]; exact ih

/-- **Two directions around a reciprocal cycle.** On one circular sequence of vertices,
take an arc to the next and an arc to the previous vertex at each site, with inverse
transports on each opposite pair. The determinant is the forward conductance product times
$1-z$ plus the backward conductance product times $1-z^{-1}$. Every mixed choice contains
an immediate reversal and vanishes. For equal conductance products the factors combine to
$2-z-z^{-1}$, not to a second independent tree term.

Source: Kenyon, [§4.2, Theorem 1, p. 7, and §7, Theorems 5–6, pp. 13–14](https://arxiv.org/pdf/1001.4028v3#page=7), for the two orientations and directed semiconductances. -/
public theorem reciprocal_cycle [Nonempty V] (p : Equiv.Perm V)
    (orbit : ∀ i j, ∃ k : ℕ, (p : V → V)^[k] i = j)
    (a b : V → R) (z : V → Rˣ) :
    (of fun i j => a i * ((if i = j then (1 : R) else 0) - if p i = j then (z i : R) else 0) +
      b i * ((if i = j then 1 else 0) - if p.symm i = j then (↑(z (p.symm i))⁻¹ : R) else 0)).det =
      (∏ i, a i) * (1-↑(∏ i, z i)) + (∏ i, b i) * (1 - (↑(∏ i, z i)⁻¹ : R)) := by
  classical
  let f (i : V) (q : Bool) := if q then p i else p.symm i
  let c (i : V) (q : Bool) := if q then a i else b i
  let g (i : V) (q : Bool) : R := if q then (z i : R) else (↑(z (p.symm i))⁻¹ : R)
  have exp := row_family (fun _ : V => Bool) f c g
  simp only [Fintype.sum_bool, f, c, g, ite_true, ite_false, Bool.false_eq_true] at exp
  let T (q : V → Bool) : R := (∏ i, c i (q i)) *
    ∏ C ∈ cycles (fun i => f i (q i)), (1 - ∏ i ∈ C, g i (q i))
  change _ = ∑ q, T q at exp; rw [exp]
  let yes (_ : V) := true; let no (_ : V) := false
  have mixed (q : V → Bool) (ny : q ≠ yes) (nn : q ≠ no) : T q = 0 := by
    obtain ⟨x, hx⟩ : ∃ x, q x = true := by simpa [no, funext_iff] using nn
    obtain ⟨i, hi, out⟩ : ∃ i, q i = true ∧ q (p i) = false := by
      by_contra! closed; apply ny; funext j; obtain ⟨k, rfl⟩ := orbit x j
      induction k with
      | zero => exact hx
      | succ k ih => rw [iterate_succ_apply']; simpa using closed _ ih
    have cycle : ({i, p i} : Finset V) ∈ cycles (fun j => f j (q j)) := by
      rw [mem_cycles]; refine ⟨insert_nonempty .., ?_, ?_⟩
      · intro j hj; simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [f, hi, out]
      · intro j hj k hk; simp only [mem_insert, mem_singleton] at hj hk
        rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
          first | exact reflR _ _ | exact ⟨1, by simp [f, hi, out]⟩
    have ne : i ≠ p i := fun eq => Bool.noConfusion (hi.symm.trans ((congrArg q eq).trans out))
    change _ * _ = 0
    rw [prod_eq_zero cycle (show 1 - (∏ j ∈ ({i, p i} : Finset V), g j (q j)) = 0 by
      simp [prod_pair ne, g, hi, out]), mul_zero]
  have ne : yes ≠ no := fun eq => Bool.noConfusion (congrFun eq (Classical.arbitrary V))
  rw [← sum_subset (s₁ := {yes, no}) (subset_univ _)
    (fun q _ out => mixed q (fun eq => out (eq ▸ mem_insert_self ..))
      (fun eq => out (eq ▸ mem_insert_of_mem (mem_singleton_self _)))), sum_pair ne]
  have rev := full_cycle (rev_orbit p orbit); have fw := full_cycle orbit
  change T yes + T no = _
  simp only [T, yes, no, f, c, g, ite_true, ite_false, Bool.false_eq_true, fw, rev, prod_singleton]
  have back : (∏ i, (↑(z (p.symm i))⁻¹ : R)) = ∏ i, (↑(z i)⁻¹ : R) :=
    p.symm.prod_comp (fun i => (↑(z i)⁻¹ : R))
  have invProd : (↑(∏ i, z i)⁻¹ : R) = ∏ i, (↑(z i)⁻¹ : R) := by
    rw [← Finset.prod_inv_distrib]; exact map_prod (Units.coeHom R) _ _
  rw [back, invProd]; simp

end MetaMathlibExt.LabeledDigraph.LineBundle
