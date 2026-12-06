/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Restricting a homogeneous polynomial to a line

If `F` is a homogeneous polynomial of degree `d` in `n` variables over a field, then its restriction
`t ↦ F(w + t v)` to the line through `w` in direction `v` is a polynomial `H` in `t` of degree at most
`d` whose coefficient of `t^d` is `F(v)`.

## Main declarations

* `MvPolynomial.IsHomogeneous.exists_polynomial_eval_line`
-/

@[expose] public section

open Polynomial MvPolynomial Finset

private lemma coeff_finset_prod_top {K : Type*} [CommSemiring K] {ι : Type*}
    {s : Finset ι} {f : ι → Polynomial K} {b : ι → ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a S hna ih =>
    rw [Finset.prod_insert hna, Finset.sum_insert hna, Finset.prod_insert hna]
    rw [coeff_mul_add_eq_of_natDegree_le (hf _ (mem_insert_self _ _))]
    · congr 1
      exact ih (fun i hi => hf i (mem_insert_of_mem hi))
    · exact (natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (mem_insert_of_mem hi))

namespace MvPolynomial.IsHomogeneous

/-- The restriction of a homogeneous polynomial `F` of degree `d` to the line `t ↦ w + t v` is a
polynomial of degree at most `d` with `t^d`-coefficient `F(v)`. -/
theorem exists_polynomial_eval_line {K : Type*} [Field K] {n : ℕ}
    (F : MvPolynomial (Fin n) K) (d : ℕ)
    (hF : F.IsHomogeneous d) (w v : Fin n → K) :
    ∃ H : Polynomial K,
      H.natDegree ≤ d ∧
      (∀ t : K, Polynomial.eval t H =
        MvPolynomial.eval (fun i => w i + v i * t) F) ∧
      H.coeff d = MvPolynomial.eval v F := by
  set φ : Fin n → Polynomial K := fun i => Polynomial.C (w i) + Polynomial.C (v i) * Polynomial.X
  set H := MvPolynomial.aeval φ F
  have hφ_deg : ∀ i, (φ i).natDegree ≤ 1 := fun i => by
    calc (φ i).natDegree
        = (Polynomial.C (w i) + Polynomial.C (v i) * Polynomial.X).natDegree := rfl
      _ ≤ max (Polynomial.C (w i)).natDegree
              (Polynomial.C (v i) * Polynomial.X).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 0 1 := by
          apply max_le_max
          · exact (Polynomial.natDegree_C (w i)).le
          · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      _ = 1 := by norm_num
  have hφ_coeff : ∀ i, (φ i).coeff 1 = v i := fun i => by
    simp [φ, Polynomial.coeff_C]
  refine ⟨H, ?_, ?_, ?_⟩
  · calc H.natDegree ≤ d * 1 :=
          MvPolynomial.aeval_natDegree_le F hF.totalDegree_le φ hφ_deg
      _ = d := Nat.mul_one d
  · intro t
    have key : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval φ).toRingHom =
        MvPolynomial.eval (fun i => w i + v i * t) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [Polynomial.algebraMap_eq, Polynomial.eval_C]
      · intro i
        simp [φ, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
    exact RingHom.congr_fun key F
  · change (MvPolynomial.aeval φ F).coeff d = MvPolynomial.eval v F
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
    simp_rw [Polynomial.algebraMap_eq]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hdeg : ∑ i ∈ s.support, s i = d := by
      have hmem := MvPolynomial.mem_support_iff.mp hs
      have h := hF hmem
      simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using h
    rw [← hdeg]
    have hpow_coeff : ∀ i, (φ i ^ s i).coeff (s i) = v i ^ s i := fun i => by
      have h := coeff_pow_of_natDegree_le (hφ_deg i) (m := s i)
      simp only [mul_one] at h
      rw [h, hφ_coeff]
    conv_rhs => arg 2; ext i; rw [← hpow_coeff i]
    exact coeff_finset_prod_top (fun i _ =>
      (natDegree_pow_le_of_le (s i) (hφ_deg i)).trans (by omega))

end MvPolynomial.IsHomogeneous
