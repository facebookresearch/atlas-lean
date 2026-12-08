/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.ZpExtensionDifferent

/-!
# Tests for the different of the layers of a totally ramified ℤ_p-extension

The computation of the integral of (1.70) applies to concrete jump data, `p = 2`, `e = 1` and
`v i = i - 1`, with `g n u = 2 ^ (n - ⌈u⌉₊)`, and (1.70) follows from (1.54) for a family of
Galois extensions whose upper ramification groups have the orders of (1.68).
-/

open IsLocalRing

/-- The integral of (1.70) for the jumps `v i = i - 1` and `p = 2`, `e = 1`. -/
example : ∃ c : ℝ, ∃ a : ℕ → ℝ, (∃ C, ∀ n, |a n| ≤ C) ∧ ∀ n : ℕ,
    ∫ u in Set.Ioi (-1 : ℝ), (1 - ((2 : ℝ) ^ (n - ⌈u⌉₊))⁻¹) =
      1 * n + c + ((2 : ℝ) ^ n)⁻¹ * a n :=
  exists_integral_upperJumps_eq_linear_add_bounded (v := fun i => (i : ℝ) - 1) (n₁ := 0)
    one_lt_two (fun i j hij => by dsimp only; linarith [(Nat.cast_le (α := ℝ)).mpr hij])
    (by simp) (fun i _ => by push_cast; ring)
    (g := fun n u => (2 : ℝ) ^ (n - ⌈u⌉₊))
    (fun n i _ u hu => by
      have hceil : ⌈u⌉₊ = i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact Nat.ceil_eq_zero.mpr (by simpa using hu.2)
        · rw [Nat.ceil_eq_iff hi.ne', Nat.cast_pred hi]
          obtain ⟨h1, h2⟩ := hu
          push_cast at h1 h2
          constructor <;> linarith
      simp only [hceil])
    (fun n u hu => by
      have hn : n ≤ ⌈u⌉₊ := by
        rcases n with _ | n
        · exact Nat.zero_le _
        · exact Nat.lt_ceil.mpr (by push_cast at hu; linarith)
      simp only [Nat.sub_eq_zero_of_le hn, pow_zero])

/-- (1.70) for a family of Galois extensions with the upper ramification groups of (1.68). -/
example {A : Type*} (K : Type*) (L : ℕ → Type*) {B G : ℕ → Type*}
    [CommRing A] [Field K] [Algebra A K] [IsDomain A]
    [IsDiscreteValuationRing A] [IsFractionRing A K]
    [∀ n, CommRing (B n)] [∀ n, Field (L n)] [∀ n, Algebra (B n) (L n)] [∀ n, Algebra A (B n)]
    [∀ n, Algebra K (L n)] [∀ n, Algebra A (L n)] [∀ n, IsScalarTower A K (L n)]
    [∀ n, IsScalarTower A (B n) (L n)] [∀ n, FiniteDimensional K (L n)]
    [∀ n, Algebra.IsSeparable K (L n)] [∀ n, IsIntegralClosure (B n) A (L n)]
    [∀ n, IsDomain (B n)] [∀ n, IsDiscreteValuationRing (B n)]
    [∀ n, Module.IsTorsionFree A (B n)]
    [∀ n, IsLocalHom (algebraMap A (B n))] [∀ n, Module.Finite A (B n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (B n) (maximalIdeal A)]
    [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, MulSemiringAction (G n) (B n)]
    [∀ n, IsGaloisGroup (G n) A (B n)]
    {p : ℕ} (hp : 1 < p) {e : ℝ} {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    (hG : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)),
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = p ^ (n - i))
    (hG_top : ∀ n u, v n < u →
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = 1) :
    ∃ c : ℝ, ∃ a : ℕ → ℝ, (∃ C, ∀ n, |a n| ≤ C) ∧ ∀ n : ℕ,
      ((emultiplicity (maximalIdeal (B n)) (differentIdeal A (B n))).toNat : ℝ) /
          (maximalIdeal (B n)).ramificationIdx A = e * n + c + ((p : ℝ) ^ n)⁻¹ * a n :=
  IsDiscreteValuationRing.exists_different_layers_eq_linear_add_bounded K L hp hv hv0 hstep hG
    hG_top
