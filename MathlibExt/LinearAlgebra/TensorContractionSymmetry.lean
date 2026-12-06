/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Vanishing contractions from index symmetries

Two standard cancellations for finite index sums: contracting a symmetric `P i j` with a tensor `A i j x`
antisymmetric in `i, j` gives `0`; and contracting a tensor `R` satisfying the cyclic (first Bianchi)
identity `R c a b d + R a b c d + R b c a d = 0` with a tensor `T` totally antisymmetric in its first three
indices gives `0`.

## Main declarations

* `sum_symm_mul_antisymm_eq_zero_and_sum_bianchi_mul_antisymm_eq_zero`
-/

@[expose] public section

open scoped BigOperators

/-- `∑ i j, P i j * A i j x = 0` for symmetric `P` and antisymmetric `A`, and
`∑ a b c, R c a b d * T b c a x = 0` when `R` satisfies the cyclic identity and `T` is antisymmetric in its
first three indices. -/
theorem sum_symm_mul_antisymm_eq_zero_and_sum_bianchi_mul_antisymm_eq_zero
    {ι α β : Type*} [Fintype ι]
    (P : ι → ι → ℝ)
    (R : ι → ι → ι → ι → ℝ)
    (A : ι → ι → α → ℝ)
    (T : ι → ι → ι → β → ℝ)
    (hP : ∀ i j, P i j = P j i)
    (hR : ∀ a b c d, R c a b d + R a b c d + R b c a d = 0)
    (hA : ∀ i j x, A i j x = -A j i x)
    (hT12 : ∀ i j k x, T i j k x = -T j i k x)
    (hT23 : ∀ i j k x, T i j k x = -T i k j x) :
    (∀ x, (∑ i, ∑ j, P i j * A i j x) = 0) ∧
      (∀ d x, (∑ a, ∑ b, ∑ c, R c a b d * T b c a x) = 0) := by
  classical
  have sum_swap (f : ι → ι → ℝ) :
      (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ (by rintro ⟨i, j⟩; rfl)
  have sum_cycle (f : ι → ι → ι → ℝ) :
      (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f k i j := by
    calc
      (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ i, ∑ k, f i j k :=
        sum_swap (fun i j ↦ ∑ k, f i j k)
      _ = ∑ j, ∑ k, ∑ i, f i j k := by
        apply Fintype.sum_congr
        intro j
        exact sum_swap (fun i k ↦ f i j k)
  constructor
  · intro x
    let S : ℝ := ∑ i, ∑ j, P i j * A i j x
    have hneg : S = -S := by
      calc
        S = ∑ i, ∑ j, P j i * A j i x := by
          dsimp [S]
          exact sum_swap (fun i j ↦ P i j * A i j x)
        _ = ∑ i, ∑ j, P i j * (-A i j x) := by
          apply Fintype.sum_congr
          intro i
          apply Fintype.sum_congr
          intro j
          rw [hP j i, hA j i x]
        _ = -S := by simp [S]
    linarith
  · intro d x
    have hTcyc : ∀ a b c, T a b c x = T b c a x := by
      intro a b c
      calc
        T a b c x = -T b a c x := hT12 a b c x
        _ = T b c a x := by rw [hT23 b a c x]; simp
    let S : ℝ := ∑ a, ∑ b, ∑ c, R c a b d * T b c a x
    let S₁ : ℝ := ∑ a, ∑ b, ∑ c, R a b c d * T b c a x
    let S₂ : ℝ := ∑ a, ∑ b, ∑ c, R b c a d * T b c a x
    have hS₁ : S₁ = S := by
      calc
        S₁ = ∑ b, ∑ c, ∑ a, R a b c d * T b c a x := by
          dsimp [S₁]
          exact sum_cycle (fun a b c ↦ R a b c d * T b c a x)
        _ = S := by
          dsimp [S]
          apply Fintype.sum_congr
          intro a
          apply Fintype.sum_congr
          intro b
          apply Fintype.sum_congr
          intro c
          rw [hTcyc a b c]
    have hS₂ : S₂ = S := by
      calc
        S₂ = ∑ c, ∑ a, ∑ b, R b c a d * T b c a x := by
          dsimp [S₂]
          symm
          exact sum_cycle (fun c a b ↦ R b c a d * T b c a x)
        _ = S := by
          dsimp [S]
          apply Fintype.sum_congr
          intro a
          apply Fintype.sum_congr
          intro b
          apply Fintype.sum_congr
          intro c
          rw [← hTcyc b c a]
    have hsum : S + S₁ + S₂ = 0 := by
      dsimp [S, S₁, S₂]
      simp_rw [← Finset.sum_add_distrib]
      simp_rw [← add_mul, hR, zero_mul]
      simp
    rw [hS₁, hS₂] at hsum
    linarith
