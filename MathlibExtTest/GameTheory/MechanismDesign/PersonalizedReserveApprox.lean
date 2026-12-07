/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveApprox
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Monopoly reserves for uniform bidders -/

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MeasureTheory Set SingleParameter

/-! ### Uniform values on `[0, 1]` -/

private lemma hf1U : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp

private lemma virtualValue_U (v : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 hf1U v = 2 * v - 1 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, div_one]
  ring

/-- The monopoly reserve of the uniform law on `[0, 1]` is `1 / 2`. -/
example : monopolyReserve (fun _ => (1 : ℝ)) 0 1 hf1U = 1 / 2 := by
  have hset : nonnegVirtualSet (fun _ => (1 : ℝ)) 0 1 hf1U = Icc (1 / 2) 1 := by
    ext v
    simp only [nonnegVirtualSet, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici, virtualValue_U]
    constructor
    · rintro ⟨⟨_, h1⟩, h⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨by linarith, h1⟩, by linarith⟩
  rw [monopolyReserve, hset, csInf_Icc (by norm_num)]

/-- **Client.** For two uniform bidders on `[0, 1]`, the Vickrey auction without reserve (all
reserves `0`) earns at most twice the eager auction with monopoly reserves. -/
example :
    ∫ t, ∑ i, (eagerReserve 2 0).pay t i
        ∂(Measure.pi (SingleParameter.valueLaw (fun _ _ => (1 : ℝ)) 0 (fun _ => 1))) ≤
      2 * ∫ t, ∑ i, (eagerReserve 2
        (fun _ => monopolyReserve (fun _ => (1 : ℝ)) 0 1 hf1U)).pay t i
          ∂(Measure.pi (SingleParameter.valueLaw (fun _ _ => (1 : ℝ)) 0 (fun _ => 1))) :=
  integral_eagerReserve_le_two_mul_monopolyReserve (f := fun _ _ => (1 : ℝ)) (a := 0)
    (b := fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)
    (fun _ => continuousOn_const) (fun _ _ _ => one_pos) (fun _ => hf1U)
    (fun _ => fun x _ y _ hxy => by
      change virtualValue (fun _ => (1 : ℝ)) 0 1 hf1U x ≤ virtualValue (fun _ => (1 : ℝ)) 0 1 hf1U y
      rw [virtualValue_U, virtualValue_U]; linarith)
    le_rfl
