/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperatorLevelN

open Matrix MatrixGroups

#check @CuspForm.heckeTm
#check @CuspForm.heckeTq
#check @CuspForm.heckeTq_apply_eq_sum
#check @CuspForm.heckeT
#check @CuspForm.levelPart_mul_primeToPart
#check @CuspForm.primeToPart_dvd
#check @CuspForm.coprime_primeToPart
#check @CuspForm.dvd_primeToPart

-- For `n = 1`, both parts are `1`.
example (N : ℕ) : CuspForm.levelPart N 1 = 1 ∧ CuspForm.primeToPart N 1 = 1 := by
  simp [CuspForm.levelPart, CuspForm.primeToPart]

-- `T_n` on weight-two cusp forms for `Γ₀(N)`, as a `ℂ`-linear map.
example (N : ℕ) [NeZero N] (n : ℕ) (hn : n ≠ 0)
    (f g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) 2) :
    CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn (f + g) =
      CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn f +
        CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn g :=
  map_add _ f g

-- The splitting of `20` for `N = 6`: `primeToPart 6 20 = 5` and `levelPart 6 20 = 4`.
example : CuspForm.primeToPart 6 20 = 5 ∧ CuspForm.levelPart 6 20 = 4 := by
  have h5 : CuspForm.primeToPart 6 20 = 5 := by
    have h1 : 5 ∣ CuspForm.primeToPart 6 20 :=
      CuspForm.dvd_primeToPart 6 (by norm_num) (by norm_num) (by decide)
    have h3 : Nat.Coprime (CuspForm.primeToPart 6 20) 6 := CuspForm.coprime_primeToPart 6 20
    have h2 : CuspForm.primeToPart 6 20 ∈ Nat.divisors 20 :=
      Nat.mem_divisors.2 ⟨CuspForm.primeToPart_dvd 6 (by norm_num), by norm_num⟩
    rw [show Nat.divisors 20 = {1, 2, 4, 5, 10, 20} by decide] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h | h | h | h | h <;> rw [h] at h1 h3 ⊢ <;>
      first | (exfalso; revert h1; decide) | (exfalso; revert h3; decide)
  refine ⟨h5, ?_⟩
  have h := CuspForm.levelPart_mul_primeToPart 6 (n := 20) (by norm_num)
  rw [h5] at h
  omega
