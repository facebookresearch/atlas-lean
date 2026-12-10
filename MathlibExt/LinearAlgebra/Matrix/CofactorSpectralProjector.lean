/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Spectral projectors from characteristic-polynomial cofactors

At each distinct root, its own cofactor is nonzero and every other cofactor vanishes. Thus the
sum of the cofactors is coprime to the characteristic polynomial. Bézout's identity and
Cayley–Hamilton give a common normalizing inverse for the evaluated cofactors.

## Main results

- `MathlibExt.LinearAlgebra.SpectralProjectors.normalized_cofactor_eq_projector`: the normalized
  cofactors act as the coordinate projections onto the maximal generalized eigenspaces.
-/

public section

namespace MathlibExt.LinearAlgebra.SpectralProjectors

open Polynomial
open scoped Polynomial

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Cofactor formula for spectral projectors.** Let $A$ be a linear endomorphism of a
finite-dimensional vector space, and suppose its characteristic polynomial splits. For each
distinct root $\lambda$, remove its whole factor $(X-\lambda)^{m_\lambda}$ from the polynomial
to obtain $c_\lambda$, where $m_\lambda$ is the algebraic multiplicity. Then
$B=\sum_\lambda c_\lambda(A)$ is invertible. The maximal generalized eigenspaces form a direct
sum, and $B^{-1}c_\lambda(A)$ is the coordinate projection onto the $\lambda$ summand along the
other summands.

Source: S. Treil, *Linear Algebra Done Wrong* (2017), Ch. 9, §3, Theorem 3.4, p. 262, with the
cofactor construction in its proof, pp. 262–263, and Lemma 3.7, p. 263
(https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf). The formulation over any
field where the characteristic polynomial splits, including the zero-dimensional case, is derived
here. -/
theorem normalized_cofactor_eq_projector (f : Module.End K V) (hf : f.charpoly.Splits) :
    let S := f.charpoly.roots.toFinset
    let c := fun i : S ↦ ∏ j ∈ Finset.univ.erase i,
      (X - C (j : K)) ^ f.charpoly.rootMultiplicity (j : K)
    let B := ∑ i : S, aeval f (c i)
    IsUnit B ∧ ∃ h : DirectSum.IsInternal (fun i : S ↦ f.maxGenEigenspace (i : K)),
      ∀ i : S, Ring.inverse B * aeval f (c i) = projector f (fun j : S ↦ (j : K)) h i := by
  classical
  let S := f.charpoly.roots.toFinset
  let m := fun i : S ↦ f.charpoly.rootMultiplicity (i : K)
  let D := fun i : S ↦ (X - C (i : K)) ^ m i
  let c := fun i : S ↦ ∏ j ∈ Finset.univ.erase i, D j
  let q := ∑ i : S, c i
  let B := aeval f q
  let P := fun i : S ↦ Ring.inverse B * aeval f (c i)
  let E := fun i : S ↦ f.maxGenEigenspace (i : K)
  have hB : B = ∑ i : S, aeval f (c i) := map_sum ..
  change IsUnit (∑ i : S, aeval f (c i)) ∧ ∃ h : DirectSum.IsInternal E, _
  rw [← hB]
  change IsUnit B ∧ ∃ h : DirectSum.IsInternal E, ∀ i, P i = projector f _ h i
  have hfac : f.charpoly = ∏ i : S, D i := by
    calc f.charpoly = (f.charpoly.roots.map (fun a ↦ X - C a)).prod :=
           hf.eq_prod_roots_of_monic f.charpoly_monic
         _ = _ := (prod_multiset_root_eq_finset_root (p := f.charpoly)).trans <|
           Finset.prod_subtype S (fun _ ↦ Iff.rfl) _
  have hprod (i : S) : D i * c i = f.charpoly := by
    rw [hfac, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hm (i : S) : 0 < m i := by
    change 0 < f.charpoly.rootMultiplicity (i : K)
    rw [← count_roots, Multiset.count_pos]
    exact Multiset.mem_toFinset.mp i.property
  have heval (i : S) : q.eval (i : K) ≠ 0 := by
    change (evalRingHom (i : K)) (∑ j : S, c j) ≠ 0
    rw [map_sum, Finset.sum_eq_single i]
    · simp only [c, map_prod, D, map_pow, map_sub, coe_evalRingHom, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _
        (sub_ne_zero.mpr (Subtype.val_injective.ne (Finset.ne_of_mem_erase hj).symm))
    · intro j _ hj
      simp only [c, map_prod, D, map_pow, map_sub, coe_evalRingHom, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
        (by simp [zero_pow (hm i).ne'])
    · simp
  have hcop : IsCoprime f.charpoly q := by
    rw [hfac]
    exact IsCoprime.prod_left fun i _ ↦ IsCoprime.pow_left <|
      (irreducible_X_sub_C (i : K)).coprime_iff_not_dvd.mpr (fun h ↦ heval i (dvd_iff_isRoot.mp h))
  obtain ⟨a, b, hab⟩ := hcop
  have hinv : aeval f b * B = 1 := by
    simpa only [map_add, map_mul, f.aeval_self_charpoly, mul_zero, zero_add, map_one, B] using
      congrArg (aeval f) hab
  have hcomm : Commute (aeval f b) B := (Commute.all b q).map (aeval f)
  have hunit : IsUnit B := ⟨⟨B, aeval f b, hcomm.eq.symm.trans hinv, hinv⟩, rfl⟩
  have hBinv : Ring.inverse B = aeval f b := by
    calc Ring.inverse B = aeval f b * B * Ring.inverse B := by rw [hinv, one_mul]
         _ = _ := Ring.mul_inverse_cancel_right _ _ hunit
  have hsum : ∑ i, P i = 1 := by
    change ∑ i, Ring.inverse B * aeval f (c i) = 1
    rw [← Finset.mul_sum, ← hB, Ring.inverse_mul_cancel _ hunit]
  have hmem (i : S) (x : V) : P i x ∈ E i := by
    apply (f.mem_maxGenEigenspace _ _).mpr
    refine ⟨m i, ?_⟩
    have hz : aeval f (D i) * P i = 0 := by
      calc aeval f (D i) * P i = aeval f (D i * (b * c i)) := by
             simp only [P, hBinv, map_mul]
           _ = aeval f (b * f.charpoly) := by rw [← hprod i]; ring_nf
           _ = 0 := by rw [map_mul, f.aeval_self_charpoly, mul_zero]
    simpa only [D, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      mul_apply_eq_comp, LinearMap.zero_apply] using DFunLike.congr_fun hz x
  have hsumx (x : V) : ∑ i, P i x = x := by
    simpa only [LinearMap.sum_apply, one_apply_eq_self] using DFunLike.congr_fun hsum x
  have htop : ⨆ i, E i = ⊤ := by
    apply top_unique
    intro x _
    rw [← hsumx x]
    exact Submodule.sum_mem _ fun i _ ↦ (le_iSup E i) (hmem i x)
  have hE := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (f.independent_maxGenEigenspace.comp (Subtype.val_injective (p := (· ∈ S)))) htop
  refine ⟨hunit, hE, fun i ↦ LinearMap.ext fun x ↦ ?_⟩
  let π := projector f (fun j : S ↦ (j : K)) hE i
  have hx := congrArg π (DFunLike.congr_fun hsum x)
  simp only [LinearMap.sum_apply, map_sum, one_apply_eq_self] at hx
  rw [Finset.sum_eq_single i] at hx
  · exact (projector_eq_self_of_mem f _ hE (hmem i x)).symm.trans hx
  · intro j _ hj
    exact projector_eq_zero_of_mem f _ hE hj (hmem j x)
  · simp

end MathlibExt.LinearAlgebra.SpectralProjectors
