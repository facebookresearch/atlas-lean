/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Graham–Hoffman–Hosoya formulas at a cut vertex

The root is the `Unit` summand. All cofactor identities are division-free and concern the
ordinary sum of all signed cofactors, not just the principal minors.
-/
universe u

namespace SimpleGraph.DistanceBlocks
open Matrix Finset
variable {I J V S : Type*} [CommRing S]

/-- **Sum of the cofactors.** Sum every entry of the adjugate; transpose does not affect this
sum, so it is also the sum of all cofactors, including their signs.

Source: Choudhury and Khare, [*The additive-multiplicative distance matrix of a graph, and a novel third invariant*, notation and Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2). -/
@[expose] public def cof [Fintype V] [DecidableEq V] (A : Matrix V V S) : S :=
  ∑ i, ∑ j, A.adjugate i j

/-- **Uniform distance shifts.** Adding the same scalar to every entry of a finite square
matrix changes its determinant by that scalar times its cofactor sum. The matrix need not
be invertible.

Source: Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2). -/
public theorem uniform_shift [Fintype V] [DecidableEq V] (A : Matrix V V S) (s : S) :
    (A + Matrix.of (fun _ _ => s)).det = A.det + s * cof A := by
  have eq : Matrix.of (fun (_ _ : V) => s) = vecMulVec (fun _ => 1) (fun _ => s) := by
    ext; simp [vecMulVec]
  rw [eq, det_add_vecMulVec]; simp [dotProduct, Matrix.mulVec, cof, mul_sum]

private abbrev idx (I : Type*) := Unit ⊕ I
private abbrev root : idx I := Sum.inl ()
private def border (s : S) (u v : I → S) (C : Matrix I I S) : Matrix (idx I) (idx I) S :=
  fromBlocks (of fun _ _ => s) (of fun _ j => u j) (of fun i _ => v i) C
private def center (A : Matrix (idx I) (idx I) S) : Matrix I I S :=
  of fun i j => A (.inr i) (.inr j) - A (.inr i) root - A root (.inr j) + A root root
private abbrev outRow (A : Matrix (idx I) (idx I) S) := fun j => A root (.inr j) - A root root
private abbrev inCol (A : Matrix (idx I) (idx I) S) := fun i => A (.inr i) root - A root root
private def shear [DecidableEq I] : Matrix (idx I) (idx I) S :=
  fromBlocks 1 0 (of fun _ _ => -1) 1
private lemma shear_det [DecidableEq I] [Fintype I] : (shear (I := I) (S := S)).det = 1 := by
  unfold shear; rw [Matrix.det_fromBlocks_zero₁₂]; simp
private lemma subtract_row [DecidableEq I] [Fintype I] (A : Matrix (idx I) (idx I) S) (j : idx I) :
    ((shear (I := I) (S := S)) * A) root j = A root j ∧
    ∀ i : I, ((shear (I := I) (S := S)) * A) (.inr i) j = A (.inr i) j - A root j := by
  constructor
  · rw [Matrix.mul_apply]; simp [Fintype.sum_sum_type, shear, root, idx]
  · intro i; rw [Matrix.mul_apply]
    simp [Fintype.sum_sum_type, shear, Matrix.one_apply, ite_mul, root, idx]; ring
private lemma subtract_col [DecidableEq I] [Fintype I] (A : Matrix (idx I) (idx I) S) (i : idx I) :
    (A * (shear (I := I) (S := S))ᵀ) i root = A i root ∧
    ∀ j : I, (A * (shear (I := I) (S := S))ᵀ) i (.inr j) = A i (.inr j) - A i root := by
  have p := subtract_row Aᵀ i
  have t : (A * (shear (I := I) (S := S))ᵀ)ᵀ = shear * Aᵀ := by
    rw [transpose_mul, transpose_transpose]
  constructor
  · exact (congrFun (congrFun t root) i).trans p.1
  · intro j; exact (congrFun (congrFun t (.inr j)) i).trans (p.2 j)
private lemma centered_det [DecidableEq I] [Fintype I] (A : Matrix (idx I) (idx I) S) :
    A.det = (border (A root root) (outRow A) (inCol A) (center A)).det := by
  have eq : (shear (I := I) (S := S)) * A * (shear (I := I) (S := S))ᵀ =
      border (A root root) (outRow A) (inCol A) (center A) := by
    ext (i | i) (j|j)
    · cases i; cases j
      exact (subtract_col ((shear (I := I) (S := S)) * A) root).1.trans (subtract_row A root).1
    · cases i; rw [(subtract_col _ root).2, (subtract_row A _).1, (subtract_row A _).1]; rfl
    · cases j; rw [(subtract_col _ _).1, (subtract_row A _).2]; rfl
    · rw [(subtract_col _ _).2, (subtract_row A _).2, (subtract_row A _).2]
      change _ = A (.inr i) (.inr j) - A (.inr i) root - A root (.inr j) + A root root; ring
  rw [← eq, det_mul, det_mul, det_transpose, shear_det, one_mul, mul_one]

private lemma add_row [Fintype I] [DecidableEq I] (a b : S) (u w v : I → S) (C : Matrix I I S) :
    (border (a + b) (u + w) v C).det = (border a u v C).det + (border b w v C).det := by
  let A := border (0 : S) 0 v C
  have replace (s : S) (t : I → S) :
      A.updateRow root (Sum.elim (fun _ => s) t) = border s t v C := by
    ext (i | i) (j|j) <;> simp [updateRow, Function.update, A, border, fromBlocks, root]
  rw [← replace, ← replace, ← replace]; rw [← det_updateRow_add]; congr 2
  funext x; cases x <;> rfl
private lemma corner [Fintype I] [DecidableEq I] (s : S) (u v : I → S) (C : Matrix I I S) :
    (border s u v C).det = s * C.det + (border 0 u v C).det := by
  have h := add_row s 0 0 u v C
  have e : border s 0 v C =
      fromBlocks (of fun (_ _ : Unit) => s) 0 (of fun i (_ : Unit) => v i) C := rfl
  rw [add_zero, zero_add, e, Matrix.det_fromBlocks_zero₁₂,
    det_unique (of fun (_ _ : Unit) => s)] at h
  exact h

/-- **Cofactor sum by rooting and centering.** For a finite square matrix $A$ over a commutative
ring, choose a row and column index $r$. Remove that row and column and replace each remaining
entry by $A_{ij}-A_{ir}-A_{rj}+A_{rr}$. The determinant of this centered matrix is the sum of
all signed cofactors of $A$. No symmetry, zero diagonal or nonsingularity is required.

Source: Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2),
for the all-ones shift, and [Definition 2.1, (2.1), p. 5](https://arxiv.org/pdf/2309.08691v1#page=5),
for the rooted minor of a graph distance matrix with zero root diagonal. The extra $A_{rr}$
term here comes from subtracting the root row and column of an arbitrary table. -/
public theorem cof_center [Fintype I] [DecidableEq I] (A : Matrix (Unit ⊕ I) (Unit ⊕ I) S) :
    cof A = (Matrix.of fun i j => A (.inr i) (.inr j) - A (.inr i) (.inl ()) -
      A (.inl ()) (.inr j) + A (.inl ()) (.inl ())).det := by
  let B := A + Matrix.of (fun _ _ => (1 : S))
  have hc : center B = center A := by ext i j; simp [center, B]; ring
  have out : outRow B = outRow A := by funext i; simp [outRow, B]
  have inc : inCol B = inCol A := by funext i; simp [inCol, B]
  have h := uniform_shift A 1; rw [one_mul] at h
  have hb := centered_det B; rw [hc, out, inc, corner] at hb
  rw [centered_det A, corner] at h
  change B.det = _ at h; rw [hb] at h
  change cof A = (center A).det
  change (A root root + 1) * (center A).det + _ = _ + cof A at h
  linear_combination -h

private def projL : idx (I ⊕ J) → idx I := Sum.elim Sum.inl (Sum.elim Sum.inr (fun _ => root))
private def projR : idx (I ⊕ J) → idx J := Sum.elim Sum.inl (Sum.elim (fun _ => root) Sum.inr)

/-- **Additive sum of two rooted distance tables.** Project each index onto both summands,
collapsing the other summand to the common root, and add the two resulting entries. For
zero root diagonals the within-side entries are unchanged, while an entry across sides
is the sum of the two directed entries through the root.

Source: Choudhury and Khare, [§1, additive distances across cut vertices, pp. 2–3](https://arxiv.org/pdf/2309.08691v1#page=2), recalling Graham, Hoffman and Hosoya. -/
public def paste (A : Matrix (Unit ⊕ I) (Unit ⊕ I) S) (B : Matrix (Unit ⊕ J) (Unit ⊕ J) S) :
    Matrix (Unit ⊕ (I ⊕ J)) (Unit ⊕ (I ⊕ J)) S :=
  A.submatrix projL projL + B.submatrix projR projR

private lemma center_paste (A : Matrix (idx I) (idx I) S) (B : Matrix (idx J) (idx J) S) :
    center (paste A B) = fromBlocks (center A) 0 0 (center B) := by
  ext (i|j) (k|l) <;> simp [paste, center, projL, projR, root] <;> ring

private lemma det_halves [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (u v : I → S) (w z : J → S) (A : Matrix I I S) (B : Matrix J J S) :
    (border 0 (Sum.elim u w) (Sum.elim v z) (fromBlocks A 0 0 B)).det =
      (border 0 u v A).det * B.det + A.det * (border 0 w z B).det := by
  let Q := fromBlocks A 0 0 B
  let x : I ⊕ J → S := Sum.elim u 0
  let y : I ⊕ J → S := Sum.elim 0 w
  have splitRow : Sum.elim u w = x + y := by funext j; cases j <;> simp [x, y]
  rw [splitRow, show (0 : S) = 0 + 0 by simp, add_row]
  let X := border 0 x (Sum.elim v z) Q
  let Y := border 0 y (Sum.elim v z) Q
  let a := Equiv.sumAssoc Unit I J
  let b := (Equiv.sumAssoc Unit J I).trans ((Equiv.refl Unit).sumCongr (Equiv.sumComm J I))
  have left : X.submatrix a a = fromBlocks (border 0 u v A) 0
      (of fun j t => Sum.elim (fun (_ : Unit) => z j) (fun (_ : I) => 0) t) B := by
    ext ((i | i) | j) ((k | k) | l) <;> rfl
  have right : Y.submatrix b b = fromBlocks (border 0 w z B) 0
      (of fun i t => Sum.elim (fun (_ : Unit) => v i) (fun (_ : J) => 0) t) A := by
    ext ((i | i) | j) ((k | k) | l) <;> rfl
  change X.det + Y.det = _
  rw [← det_submatrix_equiv_self a X, ← det_submatrix_equiv_self b Y, left, right,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]; ring

/-- **Division-free Graham–Hoffman–Hosoya identity.** For two finite rooted square tables
over a commutative ring, form the new table by adding their pullbacks under the projections
that send the opposite side to the root. The cofactor sums multiply. The determinant is the
sum of each determinant times the opposite cofactor sum. No symmetry, zero root diagonal or
invertibility is needed for these identities. With both root diagonals zero, each original
table is also the restriction to its own side.

Source: Graham, Hoffman and Hosoya, *On the distance matrix of a directed graph* (1977), as
restated by Choudhury and Khare, [Corollary 2.5, (2.19), pp. 9–10](https://arxiv.org/pdf/2309.08691v1#page=10),
for additive graph distances. Centering at the root gives the arbitrary-table version here. -/
public theorem additive_pair [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) S) (B : Matrix (Unit ⊕ J) (Unit ⊕ J) S) :
    cof (paste A B) = cof A * cof B ∧ (paste A B).det = A.det * cof B + cof A * B.det := by
  have ca : cof A = (center A).det := cof_center A
  have cb : cof B = (center B).det := cof_center B
  have cab : cof (paste A B) = (center (paste A B)).det := cof_center _
  have vp : paste A B root root = A root root + B root root := rfl
  have u : outRow (paste A B) = Sum.elim (outRow A) (outRow B) := by
    funext i; cases i <;> simp [outRow, paste, projL, projR, root]
  have v : inCol (paste A B) = Sum.elim (inCol A) (inCol B) := by
    funext i; cases i <;> simp [inCol, paste, projL, projR, root]
  constructor
  · rw [cab, ca, cb, center_paste, det_fromBlocks_zero₁₂]
  · rw [centered_det (paste A B), vp, u, v, center_paste, corner, det_fromBlocks_zero₁₂,
      det_halves, centered_det A, centered_det B, corner (A root root), corner (B root root),
      ca, cb]; ring

private abbrev inclL : idx I → idx (I ⊕ J) := Sum.map id Sum.inl
private abbrev inclR : idx J → idx (I ⊕ J) := Sum.map id Sum.inr
variable (G : SimpleGraph (Unit ⊕ (I ⊕ J)))
private abbrev LF := G.comap inclL
private abbrev RF := G.comap inclR
private abbrev Cut := ∀ i j, ¬G.Adj (.inr (.inl i)) (.inr (.inr j))

private lemma step (cut : Cut G) {a b} (e : G.Adj a b) :
    ((LF G).Adj (projL a) (projL b) ∧ projR a = projR b) ∨
    (projL a = projL b ∧ (RF G).Adj (projR a) (projR b)) := by
  rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (k | l) <;>
    first | exact Or.inl ⟨e, rfl⟩ | exact Or.inr ⟨rfl, e⟩ | exact (cut _ _ e).elim |
          exact (cut _ _ e.symm).elim
private lemma reachable_parts (cut : Cut G) {a b} (p : G.Walk a b) :
    (LF G).Reachable (projL a) (projL b) ∧ (RF G).Reachable (projR a) (projR b) := by
  induction p with
  | nil => exact ⟨Reachable.refl _, Reachable.refl _⟩
  | cons e _ ih =>
    rcases step G cut e with ⟨l, r⟩ | ⟨l, r⟩
    · exact ⟨l.reachable.trans ih.1, r ▸ ih.2⟩
    · exact ⟨l ▸ ih.1, r.reachable.trans ih.2⟩
private lemma proj_inl (i : idx I) : @projL I J (inclL i) = i := by cases i <;> rfl
private lemma proj_inr (j : idx J) : @projR I J (inclR j) = j := by cases j <;> rfl
private lemma sides_connected (cg : G.Connected) (cut : Cut G) :
    (LF G).Connected ∧ (RF G).Connected := by
  constructor
  · apply (LF G).connected_iff_exists_forall_reachable.mpr; refine ⟨root, fun w => ?_⟩
    have h := (reachable_parts G cut (cg root (inclL w)).some).1; rwa [proj_inl] at h
  · apply (RF G).connected_iff_exists_forall_reachable.mpr; refine ⟨root, fun w => ?_⟩
    have h := (reachable_parts G cut (cg root (inclR w)).some).2; rwa [proj_inr] at h
private lemma ge_parts (cg : G.Connected) (cut : Cut G) (a b) :
    (LF G).dist (projL a) (projL b) + (RF G).dist (projR a) (projR b) ≤ G.dist a b := by
  obtain ⟨p, len⟩ := cg.exists_walk_length_eq_dist a b; rw [← len]; clear len
  obtain ⟨cl, cr⟩ := sides_connected G cg cut
  induction p with
  | nil => simp
  | @cons a c b e p ih =>
    rcases step G cut e with ⟨l, r⟩ | ⟨l, r⟩
    · have tri := cl.dist_triangle (u := projL a) (v := projL c) (w := projL b)
      rw [(LF G).dist_eq_one_iff_adj.mpr l] at tri; rw [r, Walk.length_cons]; omega
    · have tri := cr.dist_triangle (u := projR a) (v := projR c) (w := projR b)
      rw [(RF G).dist_eq_one_iff_adj.mpr r] at tri; rw [l, Walk.length_cons]; omega

private lemma metric_parts (cg : G.Connected) (cut : Cut G) (a b) :
    G.dist a b = (LF G).dist (projL a) (projL b) + (RF G).dist (projR a) (projR b) := by
  refine le_antisymm ?_ (ge_parts G cg cut ..)
  obtain ⟨cl, cr⟩ := sides_connected G cg cut
  have left (i j) : G.dist (inclL i) (inclL j) ≤ (LF G).dist i j := by
    exact (show LF G →g G from ⟨inclL, fun e => e⟩).dist_le (cl i j)
  have right (i j) : G.dist (inclR i) (inclR j) ≤ (RF G).dist i j := by
    exact (show RF G →g G from ⟨inclR, fun e => e⟩).dist_le (cr i j)
  have cross (i : I) (j : J) : G.dist (.inr (.inl i)) (.inr (.inr j)) ≤
      (LF G).dist (.inr i) root + (RF G).dist root (.inr j) :=
    (cg.dist_triangle (v := root)).trans (add_le_add (left (.inr i) root) (right root (.inr j)))
  rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (k | l) <;>
    simp only [projL, projR, Sum.elim_inl, Sum.elim_inr, dist_self, zero_add, add_zero]
  · exact le_rfl
  · exact left root (.inr k)
  · exact right root (.inr l)
  · exact left (.inr i) root
  · exact left (.inr i) (.inr k)
  · exact cross i l
  · exact right (.inr j) root
  · simpa only [G.dist_comm (u := .inr (.inl k)) (v := .inr (.inr j)),
      (LF G).dist_comm (u := .inr k) (v := root),
      (RF G).dist_comm (u := root) (v := .inr j)] using cross k j
  · exact right (.inr j) (.inr l)

private noncomputable abbrev distTable {K : Type*} (F : SimpleGraph K) : Matrix K K ℤ :=
  of fun i j => (F.dist i j : ℤ)

/-- **Distance determinant and cofactor sum at an actual graph separator.** In a finite
connected simple graph, partition the nonroot vertices into two sides with no edge crossing.
Take the usual integer shortest-path distance matrices of the whole graph and of the two
restrictions, including the root on each side. The cofactor sums multiply, and the determinant
is the sum of the two products of one side's determinant with the other's cofactor sum.
Empty sides are allowed; no nonsingularity of either distance matrix is assumed.

Source: R. L. Graham, A. J. Hoffman and H. Hosoya, *On the distance matrix of a directed graph* (1977), restated in Choudhury and Khare, [Corollary 2.5, equation (2.19), pp. 9–10](https://arxiv.org/pdf/2309.08691v1#page=10); here the graph is undirected. -/
public theorem cut_vertex [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (cg : G.Connected) (cut : ∀ i j, ¬G.Adj (.inr (.inl i)) (.inr (.inr j))) :
    let A := Matrix.of fun i j => (G.dist i j : ℤ)
    let L := G.comap (Sum.map id Sum.inl : Unit ⊕ I → Unit ⊕ (I ⊕ J))
    let R := G.comap (Sum.map id Sum.inr : Unit ⊕ J → Unit ⊕ (I ⊕ J))
    let B := Matrix.of fun i j => (L.dist i j : ℤ); let C := Matrix.of fun i j => (R.dist i j : ℤ)
    cof A = cof B * cof C ∧ A.det = B.det * cof C + cof B * C.det := by
  have eq : distTable G = paste (distTable (LF G)) (distTable (RF G)) := by
    ext i j
    change (G.dist i j : ℤ) = ((LF G).dist (projL i) (projL j) : ℤ) +
      ((RF G).dist (projR i) (projR j) : ℤ)
    exact_mod_cast metric_parts G cg cut i j
  change cof (distTable G) = _ ∧ (distTable G).det = _; rw [eq]
  exact additive_pair _ _

/-- **Distance signature of a graph.** Put the integer cofactor sum in the constant coordinate
of a dual number and the determinant in its linear coordinate. Both use ordinary shortest-path
distances. As in Mathlib, natural distance is zero between vertices which cannot reach each other;
only connected graphs enter the splitting rule.

Source: Choudhury and Khare, [Corollary 2.5, equation (2.19), pp. 9–10](https://arxiv.org/pdf/2309.08691v1#page=10), for the two classical invariants. The dual number packages their product rule. -/
public noncomputable def signature {V : Type*} [Finite V] (F : SimpleGraph V) : DualNumber ℤ := by
  classical
  let := Fintype.ofFinite V
  exact ⟨cof (distTable F), (distTable F).det⟩

private lemma signature_eq {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) :
    signature F = ⟨cof (distTable F), (distTable F).det⟩ := by
  let eval (f : Fintype V) (d : DecidableEq V) : DualNumber ℤ := by
    letI := f; letI := d; exact ⟨cof (distTable F), (distTable F).det⟩
  exact congrArg₂ eval (Subsingleton.elim (Fintype.ofFinite V) inferInstance)
    (Subsingleton.elim (Classical.typeDecidableEq V) inferInstance)
private lemma reindex_cof {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (A : Matrix J J S) : cof (A.submatrix e e) = cof A := by
  unfold cof; rw [adjugate_submatrix_equiv_self]; simp only [submatrix_apply]
  calc _ = ∑ i : I, ∑ j : J, A.adjugate (e i) j := by
             apply sum_congr rfl; intro i _; exact e.sum_comp (fun j => A.adjugate (e i) j)
       _ = _ := e.sum_comp (fun i => ∑ j, A.adjugate i j)
private lemma sig_iso {V W : Type*} [Finite V] [Finite W] {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) : signature F = signature H := by
  classical
  let := Fintype.ofFinite V; let := Fintype.ofFinite W
  have d : distTable F = (distTable H).submatrix e.toEquiv e.toEquiv := by
    ext i j; change (F.dist i j : ℤ) = (H.dist (e i) (e j) : ℤ); exact_mod_cast (e.dist_eq i j).symm
  rw [signature_eq, signature_eq, d, reindex_cof, det_submatrix_equiv_self]

/-- **A certificate of successive graph separations.** An atom records the signature of a
connected piece. A relabeling may change vertex names; a split records the two actual graph
restrictions at a common vertex and concatenates their lists of pieces. Pieces need not be
maximal: recursion can stop at any connected piece reached by these splits.

Source: Choudhury and Khare, [Theorem A and its induction on pendant blocks, pp. 5–6; Corollary 2.5, equation (2.19)](https://arxiv.org/pdf/2309.08691v1#page=6), for recursive splitting. -/
public inductive Decomposes : {V : Type u} → [Finite V] → SimpleGraph V → List (DualNumber ℤ) → Prop
  | atom {V : Type u} [Finite V] (F : SimpleGraph V) (hc : F.Connected) : Decomposes F [signature F]
  | relabel {V W : Type u} [Finite V] [Finite W] {F : SimpleGraph V} {H : SimpleGraph W}
      (e : F ≃g H) {xs} (h : Decomposes F xs) : Decomposes H xs
  | cut {I J : Type u} [Finite I] [Finite J] (F : SimpleGraph (Unit ⊕ (I ⊕ J)))
      (hc : F.Connected) (separates : ∀ i j, ¬F.Adj (.inr (.inl i)) (.inr (.inr j))) {xs ys}
      (left : Decomposes (F.comap (Sum.map id Sum.inl : Unit ⊕ I → _)) xs)
      (right : Decomposes (F.comap (Sum.map id Sum.inr : Unit ⊕ J → _)) ys) :
      Decomposes F (xs ++ ys)

/-- **Multiplying block signatures.** For any witnessed cut-vertex decomposition, the dual
number of the whole graph is the product of the piece signatures. The product is commutative,
so neither attachment choices nor the order in which valid splits were performed contribute.

Source: Graham–Hoffman–Hosoya as restated by Choudhury and Khare, [equation (2.19), p. 10](https://arxiv.org/pdf/2309.08691v1#page=10). -/
public theorem signature_product {V : Type u} [Finite V] {F : SimpleGraph V} {xs}
    (h : Decomposes F xs) : signature F = xs.prod := by
  classical
  induction h with
  | atom => simp
  | relabel e h ih => exact (sig_iso e).symm.trans ih
  | @cut I J _ _ K hc sep xs ys _ _ ih jh =>
    let := Fintype.ofFinite I; let := Fintype.ofFinite J
    rw [List.prod_append, ← ih, ← jh, signature_eq, signature_eq, signature_eq]
    apply TrivSqZeroExt.ext
    · exact (cut_vertex K hc sep).1
    · have h := (cut_vertex K hc sep).2
      change (distTable K).det = cof (distTable (LF K)) * (distTable (RF K)).det +
        (distTable (LF K)).det * cof (distTable (RF K))
      rw [add_comm]; exact h

/-- **Graham–Hoffman–Hosoya block product and sum.** Given a witnessed recursive cut-vertex
decomposition of a finite connected simple graph, its cofactor sum is the product of all piece
cofactor sums. For the determinant, choose each piece in turn, multiply its determinant
by all *other* cofactor sums, and add. The pre- and post-index products handle repeated equal
pieces and zeros without cancellation or division.

Source: R. L. Graham, A. J. Hoffman and H. Hosoya, *On the distance matrix of a directed graph*, as restated in Choudhury and Khare, [Corollary 2.5, equation (2.19), p. 10](https://arxiv.org/pdf/2309.08691v1#page=10). -/
public theorem block_formula {V : Type u} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {xs}
    (h : Decomposes F xs) :
    let M := Matrix.of fun i j => (F.dist i j : ℤ)
    let cs := xs.map TrivSqZeroExt.fst
    cof M = cs.prod ∧ M.det = (xs.zipIdx.map fun p =>
      (cs.take p.2).prod * p.1.snd * (cs.drop (p.2 + 1)).prod).sum := by
  have e := signature_product h; rw [signature_eq] at e
  refine ⟨(congrArg TrivSqZeroExt.fst e).trans (TrivSqZeroExt.fst_list_prod _), ?_⟩
  exact (congrArg TrivSqZeroExt.snd e).trans (by
    rw [TrivSqZeroExt.snd_list_prod]; congr 2)

/-- **Comparison without identifying attachment vertices.** Two connected graphs with
certified decompositions whose lists of piece signatures agree up to permutation have the
same cofactor sum and distance determinant, even if their orders or cut vertices differ.

Source: Choudhury and Khare, [§1, pp. 2–3 and equation (2.19), p. 10](https://arxiv.org/pdf/2309.08691v1#page=10). -/
public theorem attachment_independence {V W : Type u} [Finite V] [Finite W]
    {F : SimpleGraph V} {H : SimpleGraph W} {xs ys} (h : Decomposes F xs) (k : Decomposes H ys)
    (same : xs.Perm ys) : signature F = signature H := by
  rw [signature_product h, signature_product k]; exact same.prod_eq

/-- **Two-determinant calculation of a distance signature.** For a supplied square table in
standard finite coordinates, compute its determinant and its cofactor sum by Bird's algorithm
on the table and its all-ones shift. This requires neither cofactors one at a time nor inversion.

Source: Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2), for the all-ones shift. The two determinant evaluations use Mathlib’s implementation of
Bird’s division-free algorithm. -/
@[expose] public def evaluate {n : ℕ} (A : Matrix (Fin n) (Fin n) S) : DualNumber S :=
  let d := BirdDet.birdDet n A.toArray
  ⟨BirdDet.birdDet n (A + Matrix.of fun _ _ => 1).toArray - d, d⟩

/-- **Exactness of the finite distance-signature calculation.** The two returned entries are
the cofactor sum and determinant, respectively, over any commutative ring.

Source: Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2). -/
public theorem evaluate_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) S) :
    evaluate A = ⟨cof A, A.det⟩ := by
  have calcD (B : Matrix (Fin n) (Fin n) S) := BirdDet.det_eq_birdDet B.toArray B.size_toArray
  unfold evaluate; simp only [ofArray_toArray] at calcD
  rw [← calcD A, ← calcD _, uniform_shift]; simp; rfl

/-- **Graph distance-table certificate.** A finite table whose entries equal all the
shortest-path distances of a graph under a bijection computes its distance signature.

Source: Choudhury and Khare, [Lemma 0.1, p. 2 and equation (2.19), p. 10](https://arxiv.org/pdf/2309.08691v1#page=2), for the invariants being certified. -/
public theorem table_certificate {V : Type*} [Finite V] {n : ℕ} (H : SimpleGraph V)
    (e : Fin n ≃ V) (M : Matrix (Fin n) (Fin n) ℤ)
    (entries : ∀ i j, M i j = (H.dist (e i) (e j) : ℤ)) : signature H = evaluate M := by
  classical
  let := Fintype.ofFinite V
  have eq : M = (distTable H).submatrix e e := Matrix.ext entries
  rw [signature_eq, evaluate_eq, eq, det_submatrix_equiv_self, reindex_cof]

/-- **Two vanishing cofactor sums force both invariants to vanish.** If two occurrences in a
witnessed cut-vertex decomposition have zero cofactor sum, the whole distance matrix has
zero determinant and zero cofactor sum. Their own determinants need not vanish.

Source: Choudhury and Khare, [Corollary 2.5, equation (2.19), p. 10](https://arxiv.org/pdf/2309.08691v1#page=10). -/
public theorem two_zero_blocks {V : Type u} [Finite V] {F : SimpleGraph V} {xs ys}
    (h : Decomposes F xs) {a b : DualNumber ℤ} (p : xs.Perm (a :: b :: ys))
    (ha : a.fst = 0) (hb : b.fst = 0) : signature F = 0 := by
  have z : a * b = 0 := by
    apply TrivSqZeroExt.ext
    · change a.fst * b.fst = 0; rw [ha, zero_mul]
    · change a.fst * b.snd + a.snd * b.fst = 0; rw [ha, hb, zero_mul, mul_zero, add_zero]
  rw [signature_product h, p.prod_eq, List.prod_cons, List.prod_cons, ← mul_assoc, z, zero_mul]

end SimpleGraph.DistanceBlocks
