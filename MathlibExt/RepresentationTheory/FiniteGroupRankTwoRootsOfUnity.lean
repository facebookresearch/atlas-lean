/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement

/-!
# Rank-two determinant factors from finite-group representations

If `X ^ |H| - 1` splits over an integral domain `R`, the reciprocal characteristic
polynomial of each matrix of a rank-two representation of `H` factors over `R`
using two `|H|`-th roots of unity, with multiplicity. When `|H| ≤ A`, these
polynomials lie in a single finite family defined using the bound `A`.

This is the determinant-polynomial step of P. Deligne and J.-P. Serre,
*Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
§8.6, p. 526 ([doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277)).
-/

public section

open Polynomial
open scoped MatrixGroups

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

private noncomputable def boundedRoots (R : Type*) [CommRing R] [IsDomain R] (A : ℕ) :
    Finset R := by
  classical
  exact (Finset.range A).biUnion fun k ↦ nthRootsFinset (k + 1) (1 : R)

private lemma mem_boundedRoots {A : ℕ} {a : R} :
    a ∈ boundedRoots R A ↔ ∃ m : ℕ, 0 < m ∧ m ≤ A ∧ a ^ m = 1 := by
  classical
  simp only [boundedRoots, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, ha⟩
    exact ⟨k + 1, Nat.succ_pos _, Nat.succ_le_of_lt hk,
      (mem_nthRootsFinset (Nat.succ_pos k) 1).mp ha⟩
  · rintro ⟨m, hm, hA, ha⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨k, Nat.lt_of_succ_le hA, (mem_nthRootsFinset (Nat.succ_pos k) 1).mpr ha⟩

/-- Over an integral domain `R`, the finite family of polynomials `(1 - α X) (1 - β X)`
with `α` and `β` roots of unity of order at most `A`. The orders need not be equal. -/
noncomputable def boundedRootUnityFactors (R : Type*) [CommRing R] [IsDomain R] (A : ℕ) :
    Finset R[X] := by
  classical
  exact ((boundedRoots R A) ×ˢ (boundedRoots R A)).image
    fun (a, b) ↦ (1 - C a * X) * (1 - C b * X)

private lemma mem_boundedRootUnityFactors {A : ℕ} {p : R[X]} :
    p ∈ boundedRootUnityFactors R A ↔
      ∃ α β : R, (∃ m : ℕ, 0 < m ∧ m ≤ A ∧ α ^ m = 1) ∧
        (∃ m : ℕ, 0 < m ∧ m ≤ A ∧ β ^ m = 1) ∧
        p = (1 - C α * X) * (1 - C β * X) := by
  classical
  simp only [boundedRootUnityFactors, Finset.mem_image, Prod.exists, Finset.mem_product,
    mem_boundedRoots, and_assoc, eq_comm]

omit [IsDomain R] in
private lemma charpoly_dvd_pow_sub_one_pow_of_pow_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} {n : ℕ} (hM : M ^ n = 1) :
    M.charpoly ∣ (X ^ n - 1 : R[X]) ^ Fintype.card ι := by
  let f := (C : R →+* R[X]).mapMatrix (m := ι)
  have hpow : (f M) ^ n = 1 := by rw [← map_pow, hM, map_one]
  -- The scalar matrix `X I` commutes with `M`, so the characteristic matrix divides
  -- `(X ^ n - 1) I`. Taking determinants gives the claimed polynomial divisibility.
  have hcomm : Commute (scalar ι (X : R[X])) (f M) :=
    scalar_commute _ (Commute.all _) _
  obtain ⟨Q, hQ⟩ := hcomm.sub_dvd_pow_sub_pow n
  rw [hpow, ← map_pow (scalar ι), ← map_one (scalar ι), ← map_sub] at hQ
  refine ⟨Q.det, ?_⟩
  simpa only [charpoly, charmatrix, f, det_mul, scalar_apply, det_diagonal, Finset.prod_const,
    Finset.card_univ] using congrArg det hQ

private lemma reverse_X_sub_C_eq (a : R) : (X - C a).reverse = 1 - C a * X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]

/-- Let `H` be a finite group, `R` an integral domain, and `ρ : H →* GL (Fin 2) R`.
Assume `X ^ |H| - 1` splits over `R` (all `|H|` roots, counted with multiplicity).
For each `h : H`, there are `|H|`-th roots of unity `α, β` in `R` such that for
`M = ρ h`, the polynomial `det (1 - X • M.map C)` is `(1 - C α * X) * (1 - C β * X)`,
the trace of `M` is `α + β`, and its determinant is `α * β`. In particular,
for every bound `A` with `|H| ≤ A`, the polynomial lies in `boundedRootUnityFactors R A`.
No separability or splitting at other exponents is required. -/
theorem exists_det_one_sub_mul_X_factor_of_finite_group {H : Type*} [Group H] [Fintype H]
    (ρ : H →* GL (Fin 2) R) (h : H) (hsplit : (X ^ Fintype.card H - 1 : R[X]).Splits) :
    let M := (ρ h : Matrix (Fin 2) (Fin 2) R)
    ∃ α β : R, α ^ Fintype.card H = 1 ∧ β ^ Fintype.card H = 1 ∧
      M.charpolyRev = (1 - C α * X) * (1 - C β * X) ∧
      M.trace = α + β ∧ M.det = α * β ∧
      ∀ A : ℕ, Fintype.card H ≤ A → M.charpolyRev ∈ boundedRootUnityFactors R A := by
  dsimp only
  let M := (ρ h : Matrix (Fin 2) (Fin 2) R)
  let n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨h⟩
  have hM : M ^ n = 1 := by
    let f := (Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ
    change (f h) ^ n = 1
    have hh : h ^ n = 1 := pow_card_eq_one
    rw [← map_pow, hh, map_one]
  have hdiv := charpoly_dvd_pow_sub_one_pow_of_pow_eq_one hM
  have hp0 : (X ^ n - 1 : R[X]) ≠ 0 := by
    simpa only [map_one] using X_pow_sub_C_ne_zero hn (1 : R)
  have hq0 := pow_ne_zero (Fintype.card (Fin 2)) hp0
  have hs : M.charpoly.Splits := (hsplit.pow _).of_dvd hq0 hdiv
  have hc : M.charpoly.roots.card = 2 := by
    rw [← hs.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hc
  have hpow (a : R) (ha : a ∈ M.charpoly.roots) : a ^ n = 1 := by
    have ha' := (mem_roots hq0).mp (Multiset.mem_of_le (roots.le_of_dvd hq0 hdiv) ha)
    have hz : (a ^ n - 1) ^ 2 = 0 := by
      simpa only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_one, Fintype.card_fin] using ha'
    by_contra hne
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hz
  have hα := hpow α (by simp [hroots])
  have hβ := hpow β (by simp [hroots])
  have hfactor : M.charpolyRev = (1 - C α * X) * (1 - C β * X) := by
    rw [← M.reverse_charpoly, hs.eq_prod_roots_of_monic M.charpoly_monic, hroots]
    simp [reverse_mul_of_domain, reverse_X_sub_C_eq]
  refine ⟨α, β, hα, hβ, hfactor, ?_, ?_, ?_⟩
  · rw [trace_eq_neg_charpoly_nextCoeff,
      hs.nextCoeff_eq_neg_sum_roots_of_monic M.charpoly_monic, neg_neg, hroots]
    simp
  · rw [det_eq_sign_charpoly_coeff, hs.coeff_zero_eq_prod_roots_of_monic M.charpoly_monic,
      charpoly_natDegree_eq_dim, Fintype.card_fin, hroots]
    simp
  · intro A hA
    exact mem_boundedRootUnityFactors.mpr ⟨α, β, ⟨n, hn, hA, hα⟩, ⟨n, hn, hA, hβ⟩, hfactor⟩

end Matrix
