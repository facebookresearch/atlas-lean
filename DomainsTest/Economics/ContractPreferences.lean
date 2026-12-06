/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Risk.CertaintyEquivalent
public import Domains.Economics.Risk.FairInsurance
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Preferences over uncertain contract payments

Use the same lottery to compare the risk-neutral value, the certainty equivalent under square
root, and full insurance at an actuarially fair premium. The calculations specialize the finite
expected-utility and insurance models; no expected-value operator is redefined here.
-/

@[expose] public section

namespace DomainsTest.Economics.ContractPreferences

open Convexity MathlibExt.Economics.ExpectedUtility MathlibExt.Economics.Risk

/-- A fair draw between two states. -/
noncomputable def fairDraw : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Zero in the first state, four in the second. -/
noncomputable def prize (o : Fin 2) : ℝ := if o = 0 then 0 else 4

/-- A risk-neutral decision maker values a mixture of the two sure prizes at `4(1-α)`. -/
theorem mix_value (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    expectedUtility prize (mix α h₀ h₁ (StdSimplex.single 0) (StdSimplex.single 1)) =
      (1 - α) * 4 := by
  rw [expectedUtility_mix, expectedUtility_single, expectedUtility_single]
  simp [prize]

/-- When only the first state can occur, even a large wage in the second is irrelevant. -/
theorem off_path_prize (u : ℝ → ℝ) (large : ℝ) :
    expectedUtility (fun i : Fin 2 => u (if i = 0 then 0 else large)) (StdSimplex.single 0) =
      u 0 := by simp [expectedUtility_single]

/-- Square-root utility is increasing and strictly risk averse on nonnegative wealth. -/
theorem sqrt_preferences : StrictMonoOn Real.sqrt (Set.Ici 0) ∧
    StrictConcaveOn ℝ (Set.Ici 0) Real.sqrt := ⟨Real.strictMonoOn_sqrt, Real.strictConcaveOn_sqrt⟩

/-- Expected wealth is two; the unique square-root certainty equivalent on `[0,4]` is one. -/
theorem certainty_equivalent : expectedUtility prize fairDraw = 2 ∧
    ∀ c, IsCertaintyEquivalent (Set.Icc 0 4) Real.sqrt prize fairDraw c ↔ c = 1 := by
  have h₄ : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hv : IsCertaintyEquivalent (Set.Icc 0 4) Real.sqrt prize fairDraw 1 := by
    constructor
    · norm_num
    · norm_num [expectedUtility, prize, fairDraw, StdSimplex.duple, Fin.sum_univ_two, h₄]
  constructor
  · norm_num [expectedUtility, prize, fairDraw, StdSimplex.duple, Fin.sum_univ_two]
  · intro c
    constructor
    · intro hc
      have hmono : StrictMonoOn Real.sqrt (Set.Icc 0 4) :=
        Real.strictMonoOn_sqrt.mono Set.Icc_subset_Ici_self
      exact IsCertaintyEquivalent.unique hmono hc hv
    · rintro rfl
      exact hv

/-- The actuarially fair premium for full cover is two. Starting with wealth five, buying full
cover leaves three in both states and weakly dominates no insurance under square-root utility. -/
theorem full_cover : (∀ o, insuredWealth fairDraw 5 prize prize o = 3) ∧
    expectedUtility (Real.sqrt ∘ insuredWealth fairDraw 5 prize 0) fairDraw ≤
      expectedUtility (Real.sqrt ∘ insuredWealth fairDraw 5 prize prize) fairDraw := by
  constructor
  · intro o
    rw [insuredWealth_self, certainty_equivalent.1]
    norm_num
  · apply expectedUtility_insuredWealth_le_full Real.strictConcaveOn_sqrt.concaveOn
    intro o
    fin_cases o <;> norm_num [Set.mem_Ici, insuredWealth, expectedUtility, prize, fairDraw,
      Fin.sum_univ_two, StdSimplex.duple]

end DomainsTest.Economics.ContractPreferences
