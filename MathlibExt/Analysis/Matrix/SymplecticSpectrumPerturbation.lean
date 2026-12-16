/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import MathlibExt.Analysis.InnerProductSpace.WeylPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Perturbation of symplectic eigenvalues

For a real positive definite matrix the Hermitian matrix $i A^{1/2} J A^{1/2}$ has paired,
nonzero eigenvalues. Take its positive half in increasing order. Weyl's inequality on this
Hermitian matrix gives the symplectic perturbation estimate after controlling the square-root
difference. All matrix norms below are Euclidean operator norms.
-/

open Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MathlibExt.Analysis.InnerProductSpace.WeylPerturbationWanted (weyl_eigenvalue_perturbation_le)

namespace Matrix
namespace SymplecticPerturbation

variable {k : ℕ}

private abbrev C := Matrix (Fin k) (Fin k) ℂ

private abbrev R := Matrix (Fin k) (Fin k) ℝ

private noncomputable def castM (A : R (k := k)) : C (k := k) := A.map Complex.ofReal

private lemma cast_mul (A B : R (k := k)) : castM (A * B) = castM A * castM B := by
  ext; simp only [castM, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma cast_sub (A B : R (k := k)) : castM (A - B) = castM A - castM B := by
  ext
  simp [castM]

private lemma cast_star (A : R (k := k)) : castM (star A) = star (castM A) := by
  ext
  simp [castM, Matrix.star_apply]

private lemma cast_pos {A : R (k := k)} (hA : A.PosSemidef) : 0 ≤ castM A := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hX, cast_mul, cast_star]; exact star_mul_self_nonneg _

private lemma cast_herm_norm {A : R (k := k)} (hA : A.IsHermitian) : ‖castM A‖ = ‖A‖ := by
  let U := hA.eigenvectorUnitary
  let ev := hA.eigenvalues
  have h : A = U.val * diagonal ev * star U.val := hA.spectral_theorem
  let V : Matrix.unitaryGroup (Fin k) ℂ := ⟨castM U.val, by
    rw [mem_unitaryGroup_iff, ← cast_star, ← cast_mul, mem_unitaryGroup_iff.mp U.2]
    ext i j; by_cases hij : i = j <;> simp [castM, Matrix.one_apply, hij]⟩
  have hc : castM A = V.val * diagonal (fun i => (ev i : ℂ)) * star V.val := by
    rw [h, cast_mul, cast_mul, cast_star]; congr 2
    ext i j; by_cases hij : i = j <;> simp [castM, hij]
  rw [hc, h, ← Unitary.coe_star, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal, l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    simpa only [Complex.norm_real] using norm_le_pi_norm ev i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa only [Complex.norm_real] using norm_le_pi_norm (fun j => (ev j : ℂ)) i)

-- Add a scalar shift and square: (√B + cI)² dominates B + c²I. Operator monotonicity
-- of the square root then bounds the one-sided difference, without commuting A and B.
private lemma root_shift (A B : C (k := k)) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    CFC.sqrt A - CFC.sqrt B ≤ algebraMap ℝ _ (Real.sqrt ‖A - B‖) := by
  let c := Real.sqrt ‖A - B‖
  let S : C (k := k) := algebraMap ℝ _ c
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; exact algebraMap_nonneg _ hc
  have h1 : A - B ≤ algebraMap ℝ _ ‖A - B‖ := IsSelfAdjoint.le_algebraMap_norm_self _ <|
    (IsSelfAdjoint.of_nonneg ha).sub (IsSelfAdjoint.of_nonneg hb)
  have h2 : B + algebraMap ℝ _ ‖A - B‖ ≤ (CFC.sqrt B + S) ^ 2 := by
    have hsq : S * S = algebraMap ℝ _ ‖A - B‖ := by
      rw [← sq]; change (algebraMap ℝ _ c) ^ 2 = _; rw [← map_pow, Real.sq_sqrt (norm_nonneg _)]
    have hpos : 0 ≤ S * CFC.sqrt B := by
      change 0 ≤ algebraMap ℝ _ c * CFC.sqrt B
      rw [← Algebra.smul_def]; exact smul_nonneg hc (CFC.sqrt_nonneg _)
    have he : (CFC.sqrt B + S) ^ 2 =
      (B + algebraMap ℝ _ ‖A - B‖) + (S * CFC.sqrt B + S * CFC.sqrt B) := by
      rw [sq, add_mul, mul_add, mul_add, CFC.sqrt_mul_sqrt_self _ hb, hsq,
        show CFC.sqrt B * S = S * CFC.sqrt B from (Algebra.commutes c _).symm]
      abel
    rw [he]; exact le_add_of_nonneg_right (add_nonneg hpos hpos)
  have hg : CFC.sqrt A ≤ CFC.sqrt B + S := by
    have hx : A ≤ B + algebraMap ℝ _ ‖A - B‖ := by exact sub_le_iff_le_add'.mp h1
    have hs := CFC.sqrt_le_sqrt _ _ (hx.trans h2)
    rwa [CFC.sqrt_sq _ (add_nonneg (CFC.sqrt_nonneg _) hS)] at hs
  exact sub_le_iff_le_add'.mpr hg

private lemma root_holder [Nonempty (Fin k)] (A B : C (k := k)) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ := by
  have lo := root_shift B A hb ha
  rw [norm_sub_rev B A] at lo
  have hl : -(algebraMap ℝ (C (k := k)) (Real.sqrt ‖A - B‖)) ≤ CFC.sqrt A - CFC.sqrt B := by
    simpa only [neg_sub] using neg_le_neg lo
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le hl (root_shift A B ha hb) <|
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).sub (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B))
  rw [norm_neg, max_self] at h
  simpa only [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h

private noncomputable def jf (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin n) ℝ)

private lemma jt (n : ℕ) : (jf n)ᵀ = -(jf n) := by
  have h := congrArg (reindex finSumFinEquiv finSumFinEquiv) (J_transpose (Fin n) ℝ)
  exact h

private lemma jsq (n : ℕ) : jf n * jf n = -1 := by
  let e := reindexAlgEquiv ℝ ℝ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))
  have h := congrArg e (J_squared (Fin n) ℝ)
  simp only [map_mul, map_neg, map_one] at h
  simpa only [jf, e, coe_reindexAlgEquiv] using h

private lemma j_unit (n : ℕ) : castM (jf n) ∈ unitaryGroup (Fin (n + n)) ℂ := by
  rw [mem_unitaryGroup_iff, ← cast_star, ← cast_mul]
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, jt, Matrix.mul_neg, jsq,
    neg_neg]
  ext i j; by_cases hij : i = j <;> simp [castM, Matrix.one_apply, hij]

private abbrev M (n : ℕ) (k : Type*) := Matrix (Fin (n + n)) (Fin (n + n)) k

private noncomputable def skew {n : ℕ} (A : M n ℝ) := CFC.sqrt A * jf n * CFC.sqrt A

private lemma skew_transpose {n : ℕ} (A : M n ℝ) : (skew A)ᵀ = -skew A := by
  have hh : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  simp [skew, transpose_mul, hh, jt, Matrix.mul_assoc]

private noncomputable def herm {n : ℕ} (A : M n ℝ) := Complex.I • castM (skew A)

private lemma hermitian {n : ℕ} (A : M n ℝ) : (herm A).IsHermitian := by
  have h : star (castM (skew A)) = -(castM (skew A)) := by
    rw [← cast_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, skew_transpose]
    ext; simp [castM]
  change star (Complex.I • castM (skew A)) = _
  rw [star_smul, h]; simp [herm]

private noncomputable def eigen {n : ℕ} (A : M n ℝ) :=
  (isSymmetric_toEuclideanLin_iff.mpr (hermitian A)).eigenvalues finrank_euclideanSpace_fin

private noncomputable def symVal {n : ℕ} (A : M n ℝ) (j : Fin n) : ℝ :=
  eigen A ⟨j.rev.val, by have := j.rev.isLt; omega⟩

private lemma cast_root {A : R (k := k)} (ha : A.PosSemidef) :
    castM (CFC.sqrt A) = CFC.sqrt (castM A) := by
  symm; apply CFC.sqrt_unique _ (cast_pos (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)))
  rw [← cast_mul, CFC.sqrt_mul_sqrt_self _ ha.nonneg]

private lemma lin_poly {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : M.toEuclideanLin.charpoly =
  M.charpoly := by
  rw [← M.toEuclideanLin.charpoly_toMatrix (EuclideanSpace.basisFun (Fin m) ℂ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private lemma herm_transpose {n : ℕ} (A : M n ℝ) : (herm A)ᵀ = -herm A := by
  have h : (castM (skew A))ᵀ = -castM (skew A) := by
    have he := congrArg castM (skew_transpose A)
    ext i j; simpa [castM] using congrArg (fun Z : M n ℂ => Z i j) he
  simp only [herm, transpose_smul, h, smul_neg]

private lemma sorted_of_poly {m : ℕ} {T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)}
    (hT : T.IsSymmetric) (a : Fin m → ℝ) (ha : Antitone a)
    (hp : T.charpoly = (diagonal (fun j => (a j : ℂ))).charpoly) :
    hT.eigenvalues finrank_euclideanSpace_fin = a := by
  classical
  have hr : T.charpoly.roots = univ.val.map (RCLike.ofReal ∘ a) := by
    rw [hp, charpoly_diagonal,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ =>
         Polynomial.X_sub_C_ne_zero _)]
    simp
  rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin]
  simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact ha.sortedGE_ofFn

-- Transposition negates the Hermitian model but leaves its characteristic polynomial
-- unchanged. Sorting the roots with multiplicity pairs opposite ends of the list.
private lemma paired {n : ℕ} (A : M n ℝ) (i : Fin (n + n)) : eigen A i = -eigen A i.rev := by
  classical
  let H := herm A
  let T := H.toEuclideanLin
  let h := isSymmetric_toEuclideanLin_iff.mpr (hermitian A)
  let b := h.eigenvectorBasis finrank_euclideanSpace_fin
  let a := eigen A
  have he : (-T).charpoly = T.charpoly := by
    rw [← show (-H).toEuclideanLin = -T from map_neg _ _, lin_poly, lin_poly, ← herm_transpose A,
      Matrix.charpoly_transpose]
  have hp : T.charpoly = (diagonal (fun j : Fin (n + n) => ((-a j.rev : ℝ) : ℂ))).charpoly := by
    rw [← he, ← LinearMap.charpoly_toMatrix (-T) b.toBasis, map_neg,
      h.toMatrix_eigenvectorBasis finrank_euclideanSpace_fin]
    change (-(diagonal (RCLike.ofReal ∘ a) : M n ℂ)).charpoly = _
    have negdiag : -(diagonal (RCLike.ofReal ∘ a) : M n ℂ) = diagonal (fun j => (-a j : ℂ)) := by
      ext j k; by_cases hj : j = k <;> simp [hj, Function.comp_def]
    rw [negdiag]
    rw [charpoly_diagonal, charpoly_diagonal]; symm
    simpa only [Complex.ofReal_neg, Fin.revPerm_apply] using
      (Equiv.prod_comp Fin.revPerm (fun j : Fin (n + n) => Polynomial.X - Polynomial.C (-a j : ℂ)))
  have ha : Antitone (fun j : Fin (n + n) => -a j.rev) := fun j k hjk =>
    neg_le_neg (h.eigenvalues_antitone finrank_euclideanSpace_fin ((Fin.rev_le_rev).mpr hjk))
  exact congrFun (sorted_of_poly h _ ha hp) i

private lemma eigen_ne_zero {n : ℕ} (A : M n ℝ) (hA : A.PosDef) (i : Fin (n + n)) :
    eigen A i ≠ 0 := by
  have hu : IsUnit (CFC.sqrt A) := isUnit_of_mul_isUnit_left (y := CFC.sqrt A) (by
    rw [CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]; exact hA.isUnit)
  have hj : IsUnit (jf n) := isUnit_iff_isUnit_det _ |>.mpr (by
    rw [jf, det_reindex_self]; exact Matrix.isUnit_det_J _ _)
  have hk : IsUnit (skew A) := (hu.mul hj).mul hu
  have hk' : IsUnit (castM (skew A)) := hk.map Complex.ofRealHom.mapMatrix
  have hh : IsUnit (herm A) := by
    change IsUnit (Complex.I • castM (skew A)); rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map (algebraMap ℂ (M n ℂ))).mul hk'
  let h := isSymmetric_toEuclideanLin_iff.mpr (hermitian A)
  have ev := h.hasEigenvalue_eigenvalues finrank_euclideanSpace_fin i
  intro hz
  change Module.End.HasEigenvalue (herm A).toEuclideanLin ((eigen A i : ℝ) : ℂ) at ev
  rw [hz, Complex.ofReal_zero] at ev
  have hu' := hh.map (Matrix.toLpLinAlgEquiv 2 (n := Fin (n + n)) (R := ℂ))
  exact (spectrum.zero_notMem ℂ hu') ev.mem_spectrum

private lemma val_pos {n : ℕ} (A : M n ℝ) (ha : A.PosDef) (j : Fin n) : 0 < symVal A j := by
  let i : Fin (n + n) := ⟨j.rev.val, by have := j.rev.isLt; omega⟩
  have hill : i ≤ i.rev := by
    change i.val ≤ (n + n) - (i.val + 1)
    dsimp only [i]
    have := j.rev.isLt
    omega
  have h := (isSymmetric_toEuclideanLin_iff.mpr (hermitian A)).eigenvalues_antitone
    finrank_euclideanSpace_fin hill
  change eigen A i.rev ≤ eigen A i at h
  change 0 < eigen A i
  have he := paired A i
  have hn := eigen_ne_zero A ha i
  rcases lt_or_gt_of_ne hn with hp | hp <;> linarith

private lemma val_mono {n : ℕ} (A : M n ℝ) : Monotone (symVal A) := by
  intro i j hij
  apply (isSymmetric_toEuclideanLin_iff.mpr (hermitian A)).eigenvalues_antitone
    finrank_euclideanSpace_fin
  exact Fin.rev_le_rev.mpr hij

open Polynomial in
private lemma val_poly {n : ℕ} (A : M n ℝ) : (herm A).charpoly =
    ∏ j : Fin n, ((X - Polynomial.C ((symVal A j : ℝ) : ℂ)) *
      (X + Polynomial.C ((symVal A j : ℝ) : ℂ))) := by
  let h := isSymmetric_toEuclideanLin_iff.mpr (hermitian A)
  have hp := h.charpoly_eq finrank_euclideanSpace_fin
  rw [lin_poly] at hp
  change (herm A).charpoly = ∏ i : Fin (n + n), (X - Polynomial.C ((eigen A i : ℝ) : ℂ)) at hp
  rw [hp, Fin.prod_univ_add, Finset.prod_mul_distrib]
  congr 1
  · have e (j : Fin n) : eigen A (Fin.castAdd n j) = symVal A j.rev := by
      unfold symVal; congr 1; ext; simp
    simp_rw [e]
    exact Equiv.prod_comp Fin.revPerm (fun j : Fin n => X - Polynomial.C ((symVal A j : ℝ) : ℂ))
  · apply Finset.prod_congr rfl; intro j _
    have he : eigen A (Fin.natAdd n j) = -symVal A j := by
      rw [paired A (Fin.natAdd n j)]
      unfold symVal
      congr 2
      ext
      change n + n - (n + j.val + 1) = n - (j.val + 1)
      omega
    rw [he, Complex.ofReal_neg, map_neg, sub_neg_eq_add]

private lemma perturb {n : ℕ} (A B : M n ℝ) (ha : A.PosDef) (hb : B.PosDef) (j : Fin n) :
    |symVal A j - symVal B j| ≤ (Real.sqrt ‖A‖ + Real.sqrt ‖B‖) * Real.sqrt ‖A - B‖ := by
  let i : Fin (n + n) := ⟨j.rev.val, by have := j.rev.isLt; omega⟩
  have : Nonempty (Fin (n + n)) := ⟨i⟩
  have hw := weyl_eigenvalue_perturbation_le
    (herm A) (herm B) (hermitian A) (hermitian B) i
  change |symVal A j - symVal B j| ≤ ‖herm A - herm B‖ at hw
  let P := CFC.sqrt (castM A); let Q := CFC.sqrt (castM B)
  let J := castM (jf n)
  have hJ : ‖J‖ ≤ 1 := by
    let U : unitaryGroup (Fin (n + n)) ℂ := ⟨J, j_unit n⟩
    exact (CStarRing.norm_coe_unitary U).le
  have hP : ‖P‖ = Real.sqrt ‖A‖ := by
    dsimp only [P]
    rw [CFC.norm_sqrt _ (cast_pos ha.posSemidef), cast_herm_norm ha.isHermitian]
  have hQ : ‖Q‖ = Real.sqrt ‖B‖ := by
    dsimp only [Q]
    rw [CFC.norm_sqrt _ (cast_pos hb.posSemidef), cast_herm_norm hb.isHermitian]
  have hdiff : ‖P - Q‖ ≤ Real.sqrt ‖A - B‖ := by
    have h := root_holder _ _ (cast_pos ha.posSemidef) (cast_pos hb.posSemidef)
    rwa [← cast_sub, cast_herm_norm (ha.isHermitian.sub hb.isHermitian)] at h
  have he (X : M n ℝ) (hX : X.PosDef) :
      herm X = Complex.I • (CFC.sqrt (castM X) * J * CFC.sqrt (castM X)) := by
    simp only [herm, skew, cast_mul, cast_root hX.posSemidef, J]
  refine hw.trans ?_; rw [he A ha, he B hb, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  change ‖P * J * P - Q * J * Q‖ ≤ _
  rw [show P * J * P - Q * J * Q = P * J * (P - Q) + (P - Q) * (J * Q) by noncomm_ring]
  calc ‖P * J * (P - Q) + (P - Q) * (J * Q)‖ ≤ _ := norm_add_le _ _
       _ ≤ ‖P * J‖ * ‖P - Q‖ + ‖P - Q‖ * ‖J * Q‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
       _ ≤ ‖P‖ * Real.sqrt ‖A - B‖ + Real.sqrt ‖A - B‖ * ‖Q‖ := by
         have hpj : ‖P * J‖ ≤ ‖P‖ :=
           (norm_mul_le P J).trans (mul_le_of_le_one_right (norm_nonneg _) hJ)
         have hjq : ‖J * Q‖ ≤ ‖Q‖ :=
           (norm_mul_le J Q).trans (mul_le_of_le_one_left (norm_nonneg _) hJ)
         exact add_le_add (mul_le_mul hpj hdiff (norm_nonneg _) (norm_nonneg _))
           (mul_le_mul hdiff hjq (norm_nonneg _) (Real.sqrt_nonneg _))
       _ = _ := by rw [hP, hQ]; ring

end SymplecticPerturbation

open SymplecticPerturbation in
/-- **Ordered symplectic eigenvalues.** For a real positive definite matrix $A$ of size $2n$,
let $J$ have block rows $(0,-I)$ and $(I,0)$. These are the $n$ largest eigenvalues of the
Hermitian matrix $iA^{1/2}JA^{1/2}$, counted with multiplicity, in increasing order.
`PosDef.symplecticEigenvalues_spec` shows that they are positive and that the spectrum consists
of them and their negatives. The positive definiteness hypothesis only restricts the domain.

Source: R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*,
J. Math. Phys. 56 (2015), 112201 (https://doi.org/10.1063/1.4935852); read in arXiv:1803.04647v1,
§1, (1)–(2), and §2, pp. 8–9 (https://arxiv.org/pdf/1803.04647v1#page=8), for the ordered
symplectic spectrum and its characterization by $iA^{1/2}JA^{1/2}$. The source uses $J$ with
the opposite sign, block rows $(0,I)$ and $(-I,0)$, and identifies its symplectic eigenvalues
with the positive eigenvalues of its own matrix $iA^{1/2}JA^{1/2}$ (§2). The sign convention
used here and the empty list are chosen here. -/
public noncomputable def PosDef.symplecticEigenvalues {n : ℕ}
    {A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} (_hA : A.PosDef) (j : Fin n) : ℝ :=
  let J := reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin n) ℝ)
  let H := Complex.I • ((CFC.sqrt A * J * CFC.sqrt A).map Complex.ofReal)
  let hH : H.IsHermitian := hermitian A
  (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues finrank_euclideanSpace_fin
    ⟨j.rev.val, by have := j.rev.isLt; omega⟩

open SymplecticPerturbation Polynomial in
/-- **Signed spectrum of the Hermitian symplectic model.** The symplectic eigenvalues $d_j$ of
real positive definite $A$ are positive and nondecreasing. The characteristic polynomial of
$iA^{1/2}JA^{1/2}$ is $\prod_j(X-d_j)(X+d_j)$, including repetitions.

Source: R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*,
J. Math. Phys. 56 (2015), 112201 (https://doi.org/10.1063/1.4935852); read in arXiv:1803.04647v1,
§2, pp. 8–9 (https://arxiv.org/pdf/1803.04647v1#page=8), for the signed eigenvalue list. The
characteristic-polynomial formulation with the opposite $J$ convention and the empty case are
derived here. -/
public theorem PosDef.symplecticEigenvalues_spec {n : ℕ} {A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    (hA : A.PosDef) :
    let d := hA.symplecticEigenvalues
    let J := reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin n) ℝ)
    let H := Complex.I • ((CFC.sqrt A * J * CFC.sqrt A).map Complex.ofReal)
    Monotone d ∧ (∀ j, 0 < d j) ∧
      H.charpoly = ∏ j, ((X - Polynomial.C (d j : ℂ)) * (X + Polynomial.C (d j : ℂ))) := by
  exact ⟨val_mono A, val_pos A hA, val_poly A⟩

open SymplecticPerturbation in
/-- **Bhatia–Jain perturbation bound for symplectic eigenvalues.** If $A,B$ are real positive
definite matrices of size $2n$, their ordered symplectic eigenvalue lists satisfy
$\max_j |d_j(A)-d_j(B)|\le (\sqrt{\|A\|_2}+\sqrt{\|B\|_2})\sqrt{\|A-B\|_2}$, with Euclidean
operator norms of matrices. The maximum of the empty list of absolute differences is taken as
zero.

Source: R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*,
J. Math. Phys. 56 (2015), 112201 (https://doi.org/10.1063/1.4935852); read in arXiv:1803.04647v1,
§1, Theorem 7, (30), p. 7 (https://arxiv.org/pdf/1803.04647v1#page=7). The empty case is derived
here. -/
public theorem PosDef.norm_symplecticEigenvalues_sub_le {n : ℕ}
    {A B : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ‖hA.symplecticEigenvalues - hB.symplecticEigenvalues‖ ≤
      (Real.sqrt ‖A‖ + Real.sqrt ‖B‖) * Real.sqrt ‖A - B‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j; exact perturb A B hA hB j

end Matrix
