/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.InformationTiming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Would you agree to participate before learning the other bidder's type?

Both bidders have an independent fair bit. There is no sale. Bidder 1 pays nothing. Bidder 0
pays 1 if bidder 1 reports `true` and receives 3 if bidder 1 reports `false`. Both bidders are
risk neutral and their payoffs are minus their transfers. The zero outside option is available
when each participation decision is made. Compare the three participation tests below.
-/

namespace AtlasTeaching.Auctions.Participation

open MathlibExt.GameTheory.MechanismDesign Finset

private abbrev Profile := Fin 2 → Bool
private noncomputable def prior (_ : Profile) : ℝ := 1 / 4
private lemma weights (v : Profile) : 0 ≤ prior v := by norm_num [prior]
private lemma mass : ∑ v, prior v = 1 := by
  have card : Fintype.card Profile = 4 := by decide
  simp [prior, card]

private def charge (v : Profile) (i : Fin 2) : ℝ :=
  if i = 0 then (if v 1 then 1 else -3) else 0

private noncomputable def u (i : Fin 2) (_ : Profile) (out : Fin 2 → ℝ) : ℝ := -out i

private def ExPostIR : Prop := ∀ i v, 0 ≤ u i v (charge v)
private def InterimIR : Prop := ∀ i t, 0 ≤ interimUtility prior u i t charge
private def ExAnteIR : Prop := ∀ i, 0 ≤ exAnteUtility prior weights mass u i charge

private lemma sum_four (f : Profile → ℝ) :
    ∑ v, f v = (f ![true, true] + f ![true, false]) +
      (f ![false, true] + f ![false, false]) := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) f
    (fun p ↦ f ![p.1, p.2]) ?_, Fintype.sum_prod_type]
  · simp only [Fintype.sum_bool]
  · intro v
    congr 1
    funext i
    fin_cases i <;> rfl

/-- All own reports give exactly the same payoff. -/
theorem charge_dsic : IsDominantStrategyIncentiveCompatible
    (fun (i : Fin 2) (_ : Bool) (out : Fin 2 → ℝ) ↦ -out i) charge := by
  intro i v r
  fin_cases i <;> simp [charge, Function.update]

/-- Bidder zero has conditional payoff one, whether its own bit is false or true.
The weighted interim payoff has half that value because each own type has mass one half. -/
private lemma weighted_zero (t : Bool) : interimUtility prior u 0 t charge = 1 / 2 := by
  rw [interimUtility, sum_filter, sum_four]
  cases t <;> norm_num [prior, u, charge]

example (t : Bool) : interimUtility prior u 0 t charge /
    (∑ v : Profile with v 0 = t, prior v) = 1 := by
  rw [weighted_zero, sum_filter, sum_four]
  cases t <;> norm_num [prior]

private lemma stays_interim : InterimIR := by
  intro i t
  fin_cases i
  · change 0 ≤ interimUtility prior u 0 t charge
    rw [weighted_zero]
    norm_num
  · rw [interimUtility, sum_filter, sum_four]
    cases t <;> norm_num [prior, u, charge]

example : InterimIR ∧ ExAnteIR ∧ ¬ ExPostIR := by
  refine ⟨stays_interim, fun i ↦ exAnteUtility_nonneg_of_interim weights mass (stays_interim i), ?_⟩
  intro h
  have contra := h 0 ![false, true]
  norm_num [u, charge] at contra

-- The first numerical exercise uses a different (correlated) prior. Both ways of averaging
-- use the same joint table: the marginal of the opponent is not its law conditional on type.
private noncomputable def corrPrior (v : Profile) : ℝ :=
  if v 0 then (if v 1 then 4 / 10 else 1 / 10) else (if v 1 then 2 / 10 else 3 / 10)

private lemma corr_nonneg (v : Profile) : 0 ≤ corrPrior v := by
  unfold corrPrior
  split <;> split <;> norm_num

private lemma corr_mass : ∑ v, corrPrior v = 1 := by
  rw [sum_four]
  norm_num [corrPrior]

private noncomputable def corrUtility (bothHigh : ℝ) (_ : Fin 2) (v : Profile) (_ : Unit) : ℝ :=
  if v 0 then (if v 1 then bothHigh else 1) else (if v 1 then -1 else 2)

private lemma corr_marginal (t : Bool) : (∑ v : Profile with v 0 = t, corrPrior v) = 1 / 2 := by
  rw [sum_filter, sum_four]
  cases t <;> norm_num [corrPrior]

example : interimUtility corrPrior (corrUtility 0) 0 false (fun _ ↦ ()) = 2 / 5 ∧
    interimUtility corrPrior (corrUtility 0) 0 true (fun _ ↦ ()) = 1 / 10 ∧
    exAnteUtility corrPrior corr_nonneg corr_mass (corrUtility 0) 0 (fun _ ↦ ()) = 1 / 2 := by
  simp only [interimUtility, sum_filter, exAnteUtility, sum_four]
  norm_num [corrPrior, corrUtility]

example : (interimUtility corrPrior (corrUtility 0) 0 false (fun _ ↦ ())) /
      (∑ v : Profile with v 0 = false, corrPrior v) = 4 / 5 ∧
    (interimUtility corrPrior (corrUtility 0) 0 true (fun _ ↦ ())) /
      (∑ v : Profile with v 0 = true, corrPrior v) = 1 / 5 := by
  rw [corr_marginal false, corr_marginal true]
  simp only [interimUtility, sum_filter, sum_four]
  norm_num [corrPrior, corrUtility]

-- On changing the payoff at the high/high profile alone, a type would now opt out after
-- learning its type, although the agent still strictly benefits before learning its type.
example : interimUtility corrPrior (corrUtility (-1 / 2)) 0 true (fun _ ↦ ()) = -1 / 10 ∧
    exAnteUtility corrPrior corr_nonneg corr_mass (corrUtility (-1 / 2)) 0
      (fun _ ↦ ()) = 3 / 10 := by
  simp only [interimUtility, sum_filter, exAnteUtility, sum_four]
  norm_num [corrPrior, corrUtility]

variable {ι O : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Ex-ante incentive compatibility against complete reporting plans is equivalent to the
conditional incentive inequalities when every own type has strictly positive marginal mass.
The common denominator is the mass of the true type, not that of the alternative report. -/
theorem exAnteIC_iff_conditionalIC (p : (∀ j, Θ j) → ℝ) (hp : ∀ θ, 0 ≤ p θ)
    (h1 : ∑ θ, p θ = 1) (u : ι → (∀ j, Θ j) → O → ℝ) (f : (∀ j, Θ j) → O)
    (hpos : ∀ i (t : Θ i), 0 < ∑ θ : (∀ j, Θ j) with θ i = t, p θ) :
    IsExAnteIncentiveCompatible p hp h1 u f ↔ ∀ i (t r : Θ i),
      interimUtility p u i t (fun θ ↦ f (Function.update θ i r)) /
          (∑ θ : (∀ j, Θ j) with θ i = t, p θ) ≤
        interimUtility p u i t f / (∑ θ : (∀ j, Θ j) with θ i = t, p θ) := by
  rw [isExAnteIncentiveCompatible_iff]
  constructor
  · intro h i t r
    exact (div_le_div_iff_of_pos_right (hpos i t)).2 (h i t r)
  · intro h i t r
    exact (div_le_div_iff_of_pos_right (hpos i t)).1 (h i t r)

end AtlasTeaching.Auctions.Participation
