/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEFX
import Mathlib.Data.Finset.Max

/-!
# Tests for maximum Nash welfare and envy-freeness up to any good

Two consequences of the main results: every two-valued instance with positive values, and every
binary instance, has an allocation that is envy-free up to any good. For binary instances it is
obtained from a maximum Nash welfare allocation of the goods that some agent values positively by
giving the other goods to an agent of least value. The counterexample shows that the choice of
that agent matters.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- Two-valued instances with positive values have an allocation that is envy-free up to any
good. -/
example {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [Nonempty ι]
    {v : ι → γ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hv : ∀ i g, v i g = a ∨ v i g = b) :
    ∃ A : γ → ι, IsEFX v A := by
  obtain ⟨A, hA⟩ := exists_isMaxNashWelfare v
  exact ⟨A, isEFX_of_isMaxNashWelfare_of_twoValued ha hab hv hA⟩

open Classical in
/-- Binary instances have an allocation that is envy-free up to any good. -/
example {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [Nonempty ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, v i g = 0 ∨ v i g = 1) :
    ∃ A : γ → ι, IsEFX v A := by
  obtain ⟨B, hB⟩ :=
    exists_isMaxNashWelfare (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g)
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ
    (fun i => value (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B i) Finset.univ_nonempty
  exact ⟨_, isEFX_of_binary_of_zeroGoods_to_least hv hB fun i => hk i (Finset.mem_univ i)⟩

open Classical in
/-- Giving the goods valued `0` by all agents to an agent of larger value can break
envy-freeness up to any good. -/
example : ∃ (v : Fin 3 → Fin 4 → ℝ) (B : {g : Fin 4 // ∃ i, 0 < v i g} → Fin 3) (k : Fin 3),
    (∀ i g, v i g = 0 ∨ v i g = 1) ∧
    IsMaxNashWelfare (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B ∧
    (∃ i, value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B i <
      value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B k) ∧
    ¬ IsEFX v (fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k) :=
  exists_not_isEFX_of_zeroGoods_to_larger

end MathlibExt.GameTheory.FairDivision.Indivisible
