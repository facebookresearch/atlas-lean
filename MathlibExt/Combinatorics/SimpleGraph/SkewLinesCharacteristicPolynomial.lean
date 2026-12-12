/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic polynomial of the skew-line graph of projective three-space

The point–line incidence matrix relates the adjacency matrix on lines to a smaller matrix on
points. Two distinct points determine one line, whereas two distinct lines have either one
common point or none. These two facts compute the two Gram matrices. Transferring a rectangular
product from lines to points reduces the characteristic polynomial to that of a scalar matrix
plus a matrix of rank one.
-/

open Matrix Polynomial Finset Module MathlibExt

namespace SimpleGraph

/-- **The skew-line graph of projective three-space.**

A vertex is a two-dimensional linear subspace of $K^4$. Distinct vertices are adjacent if
their intersection is zero, that is, if the projective lines share no projective point.

Source: B. Lv and K. Wang, *The eigenvalues of $q$-Kneser graphs*, Discrete Mathematics 312,
no. 6 (2012), 1144–1147, [DOI](https://doi.org/10.1016/j.disc.2011.11.042), read in
[arXiv:1105.2673v1, p. 1](https://arxiv.org/pdf/1105.2673v1#page=1). This is their definition
of the $q$-Kneser graph at $(v,k)=(4,2)$ when $K$ is finite; the graph for any field is
defined here. -/
@[expose] public def skewLineGraph (K : Type*) [Field K] :
    SimpleGraph {U : Submodule K (Fin 4 → K) // finrank K U = 2} where
  Adj U V := U ≠ V ∧ U.val ⊓ V.val = ⊥
  symm.symm U V h := ⟨h.1.symm, (inf_comm V.val U.val).trans h.2⟩
  loopless.irrefl _ h := h.1 rfl

namespace SkewLines

private abbrev Space (K : Type*) := Fin 4 → K
private abbrev Flat (K : Type*) [Field K] (k : ℕ) := {U : Submodule K (Space K) // finrank K U = k}
private abbrev Pt (K : Type*) [Field K] := Flat K 1
private abbrev Ln (K : Type*) [Field K] := Flat K 2

private noncomputable instance flatFin (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Fintype (Flat K k) := Fintype.ofFinite _

private noncomputable def M (K : Type*) [Field K] : Matrix (Pt K) (Ln K) ℝ := by
  classical exact fun p L ↦ if p.val ≤ L.val then 1 else 0
private noncomputable def J (ι κ : Type*) : Matrix ι κ ℝ := fun _ _ ↦ 1

section

variable (K : Type*) [Field K]

/- Number of points in projective three-space over a finite field. -/
private theorem card_pt [Fintype K] :
    Fintype.card (Pt K) = (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) := by
  calc
    _ = gaussBinom (Fintype.card K) 4 1 := by
      rw [Fintype.card_eq_nat_card]
      simpa only [Space, finrank_fin_fun, Nat.card_eq_fintype_card (α := K)] using
        Submodule.card_submodule_finrank_eq_gaussBinom K (Space K) 1
    _ = _ := by
      simp [gaussBinom]
      ring

/- Number of lines in projective three-space over a finite field. -/
private theorem card_ln [Fintype K] :
    Fintype.card (Ln K) = (Fintype.card K ^ 2 + 1) *
      (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  calc
    _ = gaussBinom (Fintype.card K) 4 2 := by
      rw [Fintype.card_eq_nat_card]
      simpa only [Space, finrank_fin_fun, Nat.card_eq_fintype_card (α := K)] using
        Submodule.card_submodule_finrank_eq_gaussBinom K (Space K) 2
    _ = _ := by
      simp [gaussBinom]
      ring

/- Points contained in a subspace are the one-dimensional subspaces of that subspace. -/
private theorem natCard_pt_le_submodule [Finite K] (U : Submodule K (Space K)) :
    Nat.card {p : Pt K // p.val ≤ U} = gaussBinom (Nat.card K) (finrank K U) 1 := by
  let e : {p : Pt K // p.val ≤ U} ≃ {W : Submodule K U // finrank K W = 1} := {
    toFun := fun ⟨p, hp⟩ ↦ ⟨p.val.comap U.subtype,
      (Submodule.comapSubtypeEquivOfLe hp).finrank_eq.trans p.property⟩
    invFun := fun ⟨W, hW⟩ ↦ ⟨⟨W.map U.subtype, (U.finrank_map_subtype_eq W).trans hW⟩,
      U.map_subtype_le W⟩
    left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| Subtype.ext <|
      (Submodule.map_comap_subtype U p.val).trans (inf_of_le_right hp)
    right_inv := fun ⟨W, _⟩ ↦ Subtype.ext <|
      Submodule.comap_map_eq_of_injective U.subtype_injective W }
  exact (Nat.card_congr e).trans (Submodule.card_submodule_finrank_eq_gaussBinom K U 1)

/- Every projective line over a field with `q` elements contains `q + 1` points. -/
private theorem natCard_pt_le_ln [Fintype K] (L : Ln K) :
    Nat.card {p : Pt K // p.val ≤ L.val} = Fintype.card K + 1 := by
  rw [natCard_pt_le_submodule, L.property, Nat.card_eq_fintype_card]
  simp [gaussBinom, add_comm]

end

section

/- A point of projective three-space over a field of order `q` lies on `q² + q + 1` lines. -/
private theorem card_lines_through_point {K : Type*} [Field K] [Fintype K] (p : Pt K) :
    Nat.card {L : Ln K // p.val ≤ L.val} = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
  have hquot : finrank K (Space K ⧸ p.val) = 3 := by
    have h := p.val.finrank_quotient_add_finrank
    rw [p.property, show finrank K (Space K) = 4 by simp [Space]] at h
    omega
  -- On every superspace of the point, the quotient map has a one-dimensional kernel.
  have dim (S : Submodule K (Space K)) (h : p.val ≤ S) :
      finrank K (S.map p.val.mkQ) + 1 = finrank K S := by
    have hk : finrank K (p.val.comap S.subtype) = 1 :=
      (Submodule.submoduleOfEquivOfLe h).finrank_eq.trans p.property
    have hr := (p.val.mkQ.comp S.subtype).finrank_range_add_finrank_ker
    rwa [LinearMap.range_comp S.subtype p.val.mkQ, S.range_subtype,
      LinearMap.ker_comp S.subtype p.val.mkQ, p.val.ker_mkQ, hk] at hr
  let e := p.val.comapMkQRelIso
  let lines : {L : Ln K // p.val ≤ L.val} ≃
      {W : Submodule K (Space K ⧸ p.val) // finrank K W = 1} := {
    toFun L := ⟨e.symm ⟨L.val.val, L.property⟩,
      Nat.succ.inj ((dim _ L.property).trans L.val.property)⟩
    invFun W := ⟨⟨(e W.val).val, by
      have h := dim (e W.val).val (e W.val).property
      change finrank K (e.symm (e W.val)) + 1 = _ at h
      rw [e.symm_apply_apply, W.property] at h
      exact h.symm⟩, (e W.val).property⟩
    left_inv L := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun S : Set.Ici p.val ↦ S.val) (e.apply_symm_apply ⟨_, L.property⟩)
    right_inv W := Subtype.ext (e.symm_apply_apply W.val) }
  rw [Nat.card_congr lines, Submodule.card_submodule_finrank_eq_gaussBinom, hquot,
    Nat.card_eq_fintype_card, gaussBinom_succ_succ _ 2 0, gaussBinom_succ_succ _ 1 0,
    gaussBinom_self]
  simp only [gaussBinom_zero_right, zero_add, pow_one, mul_one]
  ring

end

section

open Module

variable {K : Type*} [Field K]

private lemma finrank_inf_lt_of_ne {k : ℕ} {U V : Flat K k} (h : U ≠ V) :
    finrank K (U.val ⊓ V.val : Submodule K (Space K)) < k := by
  have hlt : U.val ⊓ V.val < U.val := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ h (Subtype.ext ?_)
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq) (U.property.trans V.property.symm)
  exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U.property

/- The span of two distinct points has dimension two. -/
private theorem finrank_sup_of_ne_points {p t : Pt K} (h : p ≠ t) :
    finrank K (p.val ⊔ t.val : Submodule K (Space K)) = 2 := by
  have hzero := Nat.lt_one_iff.mp (finrank_inf_lt_of_ne h)
  simpa [hzero, p.property, t.property] using Submodule.finrank_sup_add_finrank_inf_eq p.val t.val

/- Two distinct points lie on exactly one line, their span. -/
private theorem existsUnique_line_of_ne_points {p t : Pt K} (h : p ≠ t) :
    ∃! L : Ln K, p.val ≤ L.val ∧ t.val ≤ L.val := by
  have hdim := finrank_sup_of_ne_points h
  refine ⟨⟨p.val ⊔ t.val, hdim⟩, ⟨le_sup_left, le_sup_right⟩, ?_⟩
  intro L hL
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hL.1 hL.2)
    (hdim.trans L.property.symm)).symm

/- A nonzero intersection of distinct lines has dimension one. -/
private theorem finrank_inf_of_ne_lines {L T : Ln K} (h : L ≠ T) (hne : L.val ⊓ T.val ≠ ⊥) :
    finrank K (L.val ⊓ T.val : Submodule K (Space K)) = 1 := by
  exact le_antisymm (Nat.le_of_lt_succ (finrank_inf_lt_of_ne h))
    (Submodule.one_le_finrank_iff.mpr hne)

/- Two distinct lines with nonzero intersection have exactly one common point. -/
private theorem existsUnique_point_of_ne_lines {L T : Ln K} (h : L ≠ T) (hne : L.val ⊓ T.val ≠ ⊥) :
    ∃! p : Pt K, p.val ≤ L.val ∧ p.val ≤ T.val := by
  have hdim := finrank_inf_of_ne_lines h hne
  refine ⟨⟨L.val ⊓ T.val, hdim⟩, ⟨inf_le_left, inf_le_right⟩, ?_⟩
  intro p hp
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (le_inf hp.1 hp.2)
    (p.property.trans hdim.symm))

end

section

open Matrix Finset

variable (K : Type*) [Field K] [Fintype K]

local notation "q" => Fintype.card K

/- The sum of an incidence column counts the points on the line. -/
open scoped Classical in
private theorem sum_M_column
    (hs : ∀ L : Ln K, Nat.card {p : Pt K // p.val ≤ L.val} = q + 1) (L : Ln K) :
    ∑ p, M K p L = (q : ℝ) + 1 := by
  simpa only [M, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ℝ) (hs L)

/- The point Gram matrix counts all lines through a point on the diagonal, and the unique
line through a pair of distinct points off the diagonal. -/
open scoped Classical in
private theorem M_mul_transpose
    (hr : ∀ p : Pt K, Nat.card {L : Ln K // p.val ≤ L.val} = q ^ 2 + q + 1)
    (hpp : ∀ p t : Pt K, p ≠ t → ∃! L : Ln K, p.val ≤ L.val ∧ t.val ≤ L.val) :
    M K * (M K)ᵀ = ((q : ℝ) ^ 2 + q) • 1 + J (Pt K) (Pt K) := by
  ext p t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, M, ite_mul, one_mul, zero_mul, ← ite_and,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J]
  by_cases h : p = t
  · subst t
    simpa only [and_self, Finset.sum_boole, Matrix.one_apply_eq, mul_one, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → ℝ) (hr p)
  · simp only [Finset.sum_boole, Matrix.one_apply_ne h, mul_zero, zero_add, Nat.cast_eq_one]
    exact Finset.card_eq_one_iff_existsUnique.mpr (by simpa using hpp p t h)

/- Subtracting the line Gram matrix removes intersecting pairs; the scalar diagonal term
cancels the remaining diagonal entries. -/
open scoped Classical in
private theorem adjMatrix_eq_sub_transpose_mul
    (hs : ∀ L : Ln K, Nat.card {p : Pt K // p.val ≤ L.val} = q + 1)
    (hll : ∀ L T : Ln K, L ≠ T → L.val ⊓ T.val ≠ ⊥ →
      ∃! p : Pt K, p.val ≤ L.val ∧ p.val ≤ T.val) :
    (skewLineGraph K).adjMatrix ℝ = J (Ln K) (Ln K) + (q : ℝ) • 1 - (M K)ᵀ * M K := by
  ext L T
  rw [SimpleGraph.adjMatrix_apply]
  simp only [skewLineGraph, Matrix.sub_apply, Matrix.add_apply, J,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, M, ite_mul,
    one_mul, zero_mul, ← ite_and]
  by_cases h : L = T
  · subst T
    have hsum := sum_M_column K hs L
    simp only [M] at hsum
    simp [hsum, add_comm, Matrix.one_apply_eq]
  · simp only [h, ne_eq, not_false_eq_true, true_and, Matrix.one_apply_ne h, mul_zero, add_zero]
    by_cases hmeet : L.val ⊓ T.val = ⊥
    · have hnone (p : Pt K) : ¬ (p.val ≤ L.val ∧ p.val ≤ T.val) := by
        intro hp
        have hbot : p.val = ⊥ := le_bot_iff.mp (hmeet ▸ le_inf hp.1 hp.2)
        exact Nat.one_ne_zero (p.property.symm.trans (Submodule.finrank_eq_zero.mpr hbot))
      simp [hmeet, hnone]
    · have hone : (univ.filter (fun p : Pt K ↦ p.val ≤ L.val ∧ p.val ≤ T.val)).card = 1 :=
        Finset.card_eq_one_iff_existsUnique.mpr (by simpa using hll L T h hmeet)
      simp [hmeet, Finset.sum_boole, hone]

end

section

/- A constant column sum and the point Gram identity give a compression of `A` through
point space. Both the factorization and the compressed product use the same matrix `T`. -/
private theorem exists_incidence_compression {p l : Type*} [Fintype p] [Fintype l]
    [DecidableEq p] [DecidableEq l] (B : Matrix p l ℝ) (A : Matrix l l ℝ)
    (q : ℝ) (hq : 0 < q) (hpoints : (Fintype.card p : ℝ) = (q + 1) * (q ^ 2 + 1))
    (hscale : ∀ j, ∑ i, B i j = q + 1) (hG : B * Bᵀ = (q ^ 2 + q) • 1 + J p p)
    (hA : A = J l l + q • 1 - Bᵀ * B) :
    ∃ T : Matrix p p ℝ, A = q • 1 + Bᵀ * (T * B) ∧
      (T * B) * Bᵀ = (-(q ^ 2 + q)) • 1 + (q ^ 2 / (q + 1)) • J p p := by
  have hJB : J p p * B = (q + 1) • J p l := by
    ext i j
    simp [Matrix.mul_apply, J, hscale]
  have hBJ : Bᵀ * J p l = (q + 1) • J l l := by
    ext i j
    simp [Matrix.mul_apply, J, hscale]
  have hBJB : Bᵀ * (J p p * B) = (q + 1) ^ 2 • J l l := by
    rw [hJB, Matrix.mul_smul, hBJ, smul_smul, sq]
  have hJJ : J p p * J p p = (Fintype.card p : ℝ) • J p p := by
    ext i j
    simp [Matrix.mul_apply, J]
  have hn : q + 1 ≠ 0 := by positivity
  refine ⟨((q + 1) ^ 2)⁻¹ • J p p - 1, ?_, ?_⟩
  · rw [hA, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_smul, hBJB, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul]
    abel
  · rw [Matrix.mul_assoc, hG, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hJJ, hpoints]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn]
    ring

end

section

variable {p l : Type*} [Fintype p] [Fintype l] [DecidableEq p] [DecidableEq l]

private theorem charpoly_smul_one_add (s : ℝ) (N : Matrix p p ℝ) :
    (s • 1 + N).charpoly = N.charpoly.comp (X - C s) := by
  simpa only [map_neg, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal,
    ← sub_eq_add_neg, add_comm N] using N.charpoly_sub_scalar (-s)

/- The all-ones term changes one linear factor of the scalar matrix's characteristic polynomial. -/
private theorem charpoly_smul_one_add_smul_J [Nonempty p] (d c : ℝ) :
    (d • 1 + c • J p p).charpoly =
      (X - C (d + c * (Fintype.card p : ℝ))) * (X - C d) ^ (Fintype.card p - 1) := by
  have hJ : c • J p p = vecMulVec (fun _ : p ↦ c) (fun _ : p ↦ (1 : ℝ)) := by
    ext i j
    simp [J, vecMulVec]
  have hdot : (fun _ : p ↦ c) ⬝ᵥ (fun _ : p ↦ (1 : ℝ)) = c * (Fintype.card p : ℝ) := by
    simp [dotProduct, mul_comm]
  have hcard : Fintype.card p - 1 + 1 = Fintype.card p :=
    Nat.sub_add_cancel Fintype.card_pos
  have hpow : (X : ℝ[X]) ^ Fintype.card p = X * X ^ (Fintype.card p - 1) := by
    rw [← pow_succ', hcard]
  rw [charpoly_smul_one_add, hJ, charpoly_vecMulVec, hdot, hpow, smul_eq_C_mul, ← sub_mul]
  simp only [mul_comp, sub_comp, X_comp, C_comp, pow_comp, map_add, ← sub_sub]

/- Interchanging the rectangular factors reduces the characteristic polynomial to the point
matrix, with the missing dimensions contributing copies of `X - C q`. -/
private theorem charpoly_rectangular_reduction [Nonempty p] (B : Matrix p l ℝ) (T : Matrix p p ℝ)
    (A : Matrix l l ℝ) (q d c : ℝ) (hsize : Fintype.card p ≤ Fintype.card l)
    (hA : A = q • 1 + Bᵀ * (T * B)) (hP : (T * B) * Bᵀ = d • 1 + c • J p p) :
    A.charpoly = (X - C (q + d + c * (Fintype.card p : ℝ))) *
      (X - C (q + d)) ^ (Fintype.card p - 1) * (X - C q) ^ (Fintype.card l - Fintype.card p) := by
  rw [hA, charpoly_smul_one_add, charpoly_mul_comm_of_le _ _ hsize, hP,
    charpoly_smul_one_add_smul_J]
  simp only [mul_comp, pow_comp, X_comp, sub_comp, C_comp, map_add, ← sub_sub]
  rw [mul_comm]

end

section

private theorem exponents {q v N : ℕ} (hv : v = (q + 1) * (q ^ 2 + 1))
    (hN : N = (q ^ 2 + 1) * (q ^ 2 + q + 1)) :
    0 < v ∧ v ≤ N ∧ v - 1 = q ^ 3 + q ^ 2 + q ∧ N - v = q ^ 2 * (q ^ 2 + 1) := by
  have h₁ : (q + 1) * (q ^ 2 + 1) = (q ^ 3 + q ^ 2 + q) + 1 := by ring
  have h₂ : (q ^ 2 + 1) * (q ^ 2 + q + 1) = q ^ 2 * (q ^ 2 + 1) + v := by rw [hv]; ring
  omega

private theorem roots {q v : ℝ} (hq : 0 < q) (hv : v = (q + 1) * (q ^ 2 + 1)) :
    q + -(q ^ 2 + q) + q ^ 2 / (q + 1) * v = q ^ 4 ∧ q + -(q ^ 2 + q) = -(q ^ 2) := by
  have h : q + 1 ≠ 0 := by linarith
  rw [hv]
  constructor
  · field_simp
    ring
  · ring

end

open scoped Classical in
/-- **Adjacency characteristic polynomial of the projective skew-line graph.**

Let $K$ be a finite field of order $q$. On the lines of $\mathrm{PG}(3,q)$, join two lines
when they are skew. The real adjacency matrix has characteristic polynomial
$$(X-q^4)(X+q^2)^{q^3+q^2+q}(X-q)^{q^2(q^2+1)}.$$
Thus the exponents record algebraic multiplicities, not just the set of eigenvalues.

Source: B. Lv and K. Wang, *The eigenvalues of $q$-Kneser graphs*, Discrete Mathematics 312,
no. 6 (2012), 1144–1147, [DOI](https://doi.org/10.1016/j.disc.2011.11.042), read in
[arXiv:1105.2673v1, Theorem 7, p. 4](https://arxiv.org/pdf/1105.2673v1#page=4).
Their theorem gives eigenvalues and multiplicities for general $q$-Kneser graphs. This is its
$(4,2)$ case, stated as a characteristic polynomial. -/
public theorem charpoly_adjacency (K : Type*) [Field K] [Fintype K] :
    letI : Fintype {U : Submodule K (Fin 4 → K) // finrank K U = 2} := Fintype.ofFinite _
    let q := Fintype.card K
    ((skewLineGraph K).adjMatrix ℝ).charpoly =
      (X - C ((q : ℝ) ^ 4)) * (X + C ((q : ℝ) ^ 2)) ^ (q ^ 3 + q ^ 2 + q) *
        (X - C (q : ℝ)) ^ (q ^ 2 * (q ^ 2 + 1)) := by
  classical
  let q := Fintype.card K
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  obtain ⟨hp, hsize, hv, hN⟩ := exponents (card_pt K) (card_ln K)
  have : Nonempty (Pt K) := Fintype.card_pos_iff.mp hp
  have hpoints : (Fintype.card (Pt K) : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) ^ 2 + 1) := by
    exact_mod_cast card_pt K
  have hG := M_mul_transpose K card_lines_through_point (fun _ _ ↦ existsUnique_line_of_ne_points)
  have hA := adjMatrix_eq_sub_transpose_mul K (natCard_pt_le_ln K)
    (fun _ _ ↦ existsUnique_point_of_ne_lines)
  obtain ⟨T, hfactor, hsmall⟩ := exists_incidence_compression (M K) ((skewLineGraph K).adjMatrix ℝ)
    (q : ℝ) hq hpoints (sum_M_column K (natCard_pt_le_ln K)) hG hA
  have h := charpoly_rectangular_reduction (M K) T _ _ _ _ hsize hfactor hsmall
  obtain ⟨hlarge, hneg⟩ := roots hq hpoints
  rw [hlarge, hneg, map_neg, sub_neg_eq_add, hv, hN] at h
  exact h

end SkewLines

end SimpleGraph
