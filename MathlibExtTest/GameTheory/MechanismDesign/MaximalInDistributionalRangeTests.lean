/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange
import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.GameTheory.MechanismDesign.MaximalInDistributionalRange

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange

/-! ### Normalization -/

example : ∑ a, (fairLaw a).toReal = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one fairLaw

example (a : Bool) : (fairLaw a).toReal = 1 / 2 := fairLaw_apply a

-- Unit weights on both outcomes sum to 2, so they are not the masses of any law.
example : ¬ ∃ μ : PMF Bool, ∀ a, (μ a).toReal = 1 := by
  rintro ⟨μ, hμ⟩
  have h := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one μ
  simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_bool] at h
  norm_num at h

example : expectation fairLaw (fun a ↦ if a then (4 : ℝ) else 0) = 2 := by
  rw [expectation_fairLaw]
  norm_num

/-! ### A two-law range with two agents -/

private noncomputable def range : Set (PMF Bool) := {fairLaw, PMF.pure true}

private theorem fair_mem : fairLaw ∈ range := Or.inl rfl

private theorem pure_mem : PMF.pure true ∈ range := Or.inr rfl

-- The welfare test that both the law rule and the seeded rules use.
private def prefersTrue (v : Fin 2 → Bool → ℝ) : Prop :=
  expectedWelfare v fairLaw ≤ expectedWelfare v (PMF.pure true)

private noncomputable def lawRule (v : Fin 2 → Bool → ℝ) : range := by
  classical
  exact if prefersTrue v then ⟨PMF.pure true, pure_mem⟩ else ⟨fairLaw, fair_mem⟩

private theorem lawRule_midr : IsMaximalInDistributionalRange range lawRule := by
  classical
  rintro v ⟨μ, hμ | hμ⟩ <;> subst hμ <;> by_cases hp : prefersTrue v <;>
    simp only [lawRule, hp, ite_true, ite_false] <;> first | exact le_rfl | exact hp |
      exact le_of_lt (lt_of_not_ge hp)

-- Seed `c` is a fair coin; when the law rule picks the point mass, the seed is ignored.
-- Payments are realized Groves payments with zero pivot terms.
private noncomputable def seedRule (c : Bool) (r : Fin 2 → Bool → ℝ) : Bool × (Fin 2 → ℝ) := by
  classical
  exact ((if prefersTrue r then true else c),
    fun i ↦ 0 - VCG.othersWelfare r i (if prefersTrue r then true else c))

private noncomputable def seeded : RandomizedMechanism (fun _ : Fin 2 ↦ Bool → ℝ)
    (Bool × (Fin 2 → ℝ)) :=
  fairLaw.map seedRule

private theorem seeded_law (r : Fin 2 → Bool → ℝ) :
    seeded.map (fun g ↦ (g r).1) = lawRule r := by
  classical
  rw [seeded, PMF.map_comp]
  by_cases hp : prefersTrue r
  · have he : (fun g : (Fin 2 → Bool → ℝ) → Bool × (Fin 2 → ℝ) ↦ (g r).1) ∘ seedRule =
        Function.const Bool true := by
      funext c
      simp [seedRule, hp]
    rw [he, PMF.map_const]
    simp [lawRule, hp]
  · have he : (fun g : (Fin 2 → Bool → ℝ) → Bool × (Fin 2 → ℝ) ↦ (g r).1) ∘ seedRule = id := by
      funext c
      simp [seedRule, hp]
    rw [he, PMF.map_id]
    simp [lawRule, hp]

-- The general bridge: the seeded randomized mechanism is truthful in expectation.
private theorem seeded_truthful : seeded.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_realizedGroves lawRule_midr (h := fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    seeded seeded_law (by
      intro g hg r i
      rw [seeded, PMF.support_map] at hg
      obtain ⟨c, -, rfl⟩ := hg
      rfl)

example : seeded.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) := seeded_truthful

-- Agent 0 values `true` at 1; agent 1 values `false` at 3.
private def truth (i : Fin 2) (a : Bool) : ℝ :=
  if i = 0 then (if a then 1 else 0) else (if a then 0 else 3)

-- Agent 0 overstates `true` at 10.
private def lie : Bool → ℝ := fun a ↦ if a then 10 else 0

private theorem truth_law : (lawRule truth : PMF Bool) = fairLaw := by
  classical
  have hn : ¬ prefersTrue truth := by
    simp only [prefersTrue, expectedWelfare, expectation_fairLaw, expectation_pure]
    norm_num [VCG.welfare, truth, Fin.sum_univ_two]
  simp [lawRule, hn]

private theorem lie_law : (lawRule (Function.update truth 0 lie) : PMF Bool) = PMF.pure true := by
  classical
  have hp : prefersTrue (Function.update truth 0 lie) := by
    simp only [prefersTrue, expectedWelfare, expectation_fairLaw, expectation_pure]
    norm_num [VCG.welfare, truth, lie, Fin.sum_univ_two, Function.update]
  simp [lawRule, hp]

private theorem others_zero (r : Fin 2 → Bool → ℝ) (a : Bool) :
    VCG.othersWelfare r 0 a = r 1 a := by
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [VCG.othersWelfare, he]

-- Truthful expected utility of agent 0: E[1·true] + E[3·false] = 1/2 + 3/2 = 2.
private theorem truth_utility :
    expectedUtility (fun u ↦ (lawRule u : PMF Bool)) (fun _ _ ↦ 0) 0 (truth 0) truth = 2 := by
  simp only [expectedUtility, expectedGrovesPayment, expectedOthersWelfare, truth_law,
    expectation_fairLaw, others_zero]
  norm_num [truth]

-- After the lie, the law is the point mass on `true`; the true value of agent 0 is still 1
-- (not the reported 10), and agent 1's true value of `true` is 0.
private theorem lie_utility :
    expectedUtility (fun u ↦ (lawRule u : PMF Bool)) (fun _ _ ↦ 0) 0 (truth 0)
      (Function.update truth 0 lie) = 1 := by
  simp only [expectedUtility, expectedGrovesPayment, expectedOthersWelfare, lie_law,
    expectation_pure, others_zero]
  norm_num [truth, Function.update]

example : expectedUtility (fun u ↦ (lawRule u : PMF Bool)) (fun _ _ ↦ 0) 0 (truth 0)
      (Function.update truth 0 lie) ≤
    expectedUtility (fun u ↦ (lawRule u : PMF Bool)) (fun _ _ ↦ 0) 0 (truth 0) truth :=
  expectedUtility_truthful lawRule_midr (fun _ _ _ ↦ rfl) 0 truth lie

-- The same numbers come out of the randomized mechanism's own expectation.
example : seeded.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) 0 (truth 0)
    (Function.update truth 0 lie) 1 := by
  have h := hasExpectedUtility_of_payments seeded 0 (truth 0) (Function.update truth 0 lie)
    (fun a ↦ 0 - VCG.othersWelfare (Function.update truth 0 lie) 0 a) (by
      intro g hg
      rw [seeded, PMF.support_map] at hg
      obtain ⟨c, -, rfl⟩ := hg
      rfl)
  rw [seeded_law, lie_law, expectation_pure, expectation_pure, others_zero] at h
  convert h using 1
  norm_num [truth, Function.update]

-- Feasibility: if the feasible set were `{true}`, the fair law would violate it; with both
-- outcomes feasible, every sampled outcome of every seed is feasible.
example : ¬ fairLaw.support ⊆ {true} := by
  intro h
  have hf : false ∈ fairLaw.support := by simp [fairLaw]
  simpa using h hf

example {g : (Fin 2 → Bool → ℝ) → Bool × (Fin 2 → ℝ)} (hg : g ∈ seeded.support)
    (r : Fin 2 → Bool → ℝ) : (g r).1 ∈ (Set.univ : Set Bool) :=
  sampled_mem_of_support_subset (fun _ _ ↦ Set.subset_univ _) seeded seeded_law hg r

/-! ### Point masses recover MIR -/

private def pointRange : Set Bool := Set.univ

private noncomputable def pointRule (v : Fin 2 → Bool → ℝ) : pointRange := by
  classical
  exact if VCG.welfare v false ≤ VCG.welfare v true then ⟨true, trivial⟩ else ⟨false, trivial⟩

private theorem pointRule_mir : MaximalInRange.IsMaximalInRange pointRange pointRule := by
  classical
  rintro v ⟨a, -⟩
  by_cases hp : VCG.welfare v false ≤ VCG.welfare v true <;> cases a <;>
    simp only [pointRule, hp, ite_true, ite_false] <;>
    first | exact le_rfl | exact le_of_lt (lt_of_not_ge hp)

example : IsMaximalInDistributionalRange (PMF.pure '' pointRange)
    (fun v ↦ ⟨PMF.pure (pointRule v : Bool), (pointRule v : Bool), (pointRule v).2, rfl⟩) :=
  isMaximalInDistributionalRange_pure pointRule_mir

example (v : Fin 2 → Bool → ℝ) (i : Fin 2) :
    expectedGrovesPayment (fun u ↦ PMF.pure (pointRule u : Bool)) (fun _ _ ↦ 0) v i =
      VCG.grovesPayment (fun u ↦ (pointRule u : Bool)) (fun _ _ ↦ 0) v i :=
  expectedGrovesPayment_pure _ _ v i

/-! ### The fair report-switched coin -/

-- Each report gives the true type `highTrue` expected utility 1/2.
example : fairCoinMechanism.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) ()
    (MaximalInRange.highTrue ()) MaximalInRange.highTrue (1 / 2) := by
  convert fairCoin_hasExpectedUtility (MaximalInRange.highTrue ()) MaximalInRange.highTrue
    using 1
  norm_num [MaximalInRange.highTrue]

example : fairCoinMechanism.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) ()
    (MaximalInRange.highTrue ()) (Function.update MaximalInRange.highTrue () fun _ ↦ 0)
    (1 / 2) := by
  convert fairCoin_hasExpectedUtility (MaximalInRange.highTrue ())
    (Function.update MaximalInRange.highTrue () fun _ ↦ 0) using 1
  norm_num [MaximalInRange.highTrue]

-- The expectation after the lie uses the true type: it is not the zero valuation's 0.
example : ¬ fairCoinMechanism.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) ()
    (MaximalInRange.highTrue ()) (Function.update MaximalInRange.highTrue () fun _ ↦ 0) 0 := by
  intro h
  have h' := fairCoin_hasExpectedUtility (MaximalInRange.highTrue ())
    (Function.update MaximalInRange.highTrue () fun _ ↦ 0)
  have he := h.unique h'
  norm_num [MaximalInRange.highTrue] at he

example (r : Unit → Bool → ℝ) : fairCoinMechanism.map (fun g ↦ (g r).1) = fairLaw :=
  fairCoin_law r

-- Both seeds are realized with positive probability.
example : coinRule false ∈ fairCoinMechanism.support := coinRule_mem_support false

example : coinRule true ∈ fairCoinMechanism.support := coinRule_mem_support true

-- Seed `true`: truth gives the poor outcome `false`, the lie gives the good outcome `true`.
example : (coinRule true MaximalInRange.highTrue).1 = false := by
  norm_num [coinRule, MaximalInRange.highTrue]

example : (coinRule true (Function.update MaximalInRange.highTrue () fun _ ↦ 0)).1 = true := by
  simp [coinRule]

-- Seed `false` rewards the truth instead.
example : (coinRule false MaximalInRange.highTrue).1 = true := by
  norm_num [coinRule, MaximalInRange.highTrue]

example : fairCoinMechanism.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  fairCoin_isTruthfulInExpectation

example : ¬ fairCoinMechanism.IsUniversallyTruthful (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  fairCoin_not_isUniversallyTruthful

/-! ### Contrast: the same marginals without report-dependent coupling -/

-- The outcome is the seed itself, whatever the report, and nothing is charged.
private def seedOnlyRule (c : Bool) (_ : Unit → Bool → ℝ) : Bool × (Unit → ℝ) := (c, fun _ ↦ 0)

private noncomputable def seedOnly :
    RandomizedMechanism (fun _ : Unit ↦ Bool → ℝ) (Bool × (Unit → ℝ)) :=
  fairLaw.map seedOnlyRule

-- At every report, the sampled outcome has the same fair law as in the report-switched coin.
private theorem seedOnly_law (r : Unit → Bool → ℝ) :
    seedOnly.map (fun g ↦ (g r).1) = fairCoinMechanism.map (fun g ↦ (g r).1) := by
  rw [fairCoin_law, seedOnly, PMF.map_comp]
  exact PMF.map_id fairLaw

-- Every rule in its support ignores the report, so it is universally truthful.
example : seedOnly.IsUniversallyTruthful (Taxation.quasilinearUtility (fun _ θ ↦ θ)) := by
  intro g hg i θ t
  rw [seedOnly, PMF.support_map] at hg
  obtain ⟨c, -, rfl⟩ := hg
  exact le_rfl

example : seedOnly.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_realizedGroves fairCoin_isMaximalInDistributionalRange
    (h := fun _ _ ↦ 0) (fun _ _ _ ↦ rfl) seedOnly
    (fun r ↦ (seedOnly_law r).trans (fairCoin_law r)) (by
      intro g hg r i
      rw [seedOnly, PMF.support_map] at hg
      obtain ⟨c, -, rfl⟩ := hg
      simp [seedOnlyRule, VCG.othersWelfare])

-- The report-switched coin, with the same marginals, is not universally truthful.
example : ¬ fairCoinMechanism.IsUniversallyTruthful (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  fairCoin_not_isUniversallyTruthful

-- A fixed seed's realized charge need not equal the expected Groves payment: in the seeded
-- two-agent mechanism above, agent 0 at the truthful profile is charged -3 when the seed samples
-- `false` and 0 when it samples `true`, with mean -3/2.
example : (seedRule false truth).2 0 = -3 ∧ (seedRule true truth).2 0 = 0 ∧
    expectedGrovesPayment (fun u ↦ (lawRule u : PMF Bool)) (fun _ _ ↦ 0) truth 0 = -3 / 2 := by
  classical
  have hn : ¬ prefersTrue truth := by
    simp only [prefersTrue, expectedWelfare, expectation_fairLaw, expectation_pure]
    norm_num [VCG.welfare, truth, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · simp only [seedRule, hn, ite_false, others_zero]
    norm_num [truth]
  · simp only [seedRule, hn, ite_false, others_zero]
    norm_num [truth]
  · simp only [expectedGrovesPayment, expectedOthersWelfare, truth_law, expectation_fairLaw,
      others_zero]
    norm_num [truth]

/-! ### Hypothesis controls: own-report-independent pivot and MIDR maximality -/

-- A report-dependent pivot `h () r = r () true` on the singleton range `{PMF.pure true}` satisfies
-- MIDR, the marginal-law condition, support payments, and mean-payment = expectedGrovesPayment,
-- yet truthfulness in expectation fails: `highTrue` gets utility 0 truthfully and 1 by bidding 0.
private noncomputable def singletonRange : Set (PMF Bool) := {PMF.pure true}

private noncomputable def constTrueLaw (_ : Unit → Bool → ℝ) : singletonRange :=
  ⟨PMF.pure true, rfl⟩

private def ownPivot (_ : Unit) (r : Unit → Bool → ℝ) : ℝ := r () true

private noncomputable def ownPivotMech :
    RandomizedMechanism (fun _ : Unit ↦ Bool → ℝ) (Bool × (Unit → ℝ)) :=
  PMF.pure fun r ↦ (true, fun _ ↦ r () true)

example : IsMaximalInDistributionalRange singletonRange constTrueLaw := by
  intro v μ
  rw [Set.mem_singleton_iff.1 μ.2]
  exact le_rfl

example (r : Unit → Bool → ℝ) : ownPivotMech.map (fun g ↦ (g r).1) = constTrueLaw r := by
  simp [ownPivotMech, constTrueLaw, PMF.map]

example (r : Unit → Bool → ℝ) :
    expectation (constTrueLaw r : PMF Bool) (fun _ ↦ r () true) =
      expectedGrovesPayment (fun u ↦ (constTrueLaw u : PMF Bool)) ownPivot r () := by
  simp [constTrueLaw, expectedGrovesPayment, expectedOthersWelfare, expectation_pure, ownPivot,
    VCG.othersWelfare]

example : ¬ VCG.IndependentOfOwn ownPivot := by
  intro h
  have h0 := h () MaximalInRange.highTrue (fun _ ↦ 0)
  simp [ownPivot, MaximalInRange.highTrue] at h0

example : ¬ ownPivotMech.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) := by
  intro ht
  obtain ⟨e₁, e₂, h₁, h₂, hle⟩ := ht () MaximalInRange.highTrue (fun _ ↦ 0)
  rw [ownPivotMech, RandomizedMechanism.hasExpectedUtility_pure_iff] at h₁ h₂
  simp only [Taxation.quasilinearUtility, MaximalInRange.highTrue, Function.update_self,
    ite_true] at h₁ h₂
  linarith

-- Membership in a fixed range alone does not imply the deviation welfare bound: choosing the
-- less-valued point mass in `{PMF.pure false, PMF.pure true}` gives a strictly higher welfare
-- under the original profile when the reported ranking is reversed.
private noncomputable def twoPointRange : Set (PMF Bool) := {PMF.pure false, PMF.pure true}

private noncomputable def minPointRule (v : Unit → Bool → ℝ) : twoPointRange := by
  classical
  exact if v () false ≤ v () true then ⟨PMF.pure false, Or.inl rfl⟩ else ⟨PMF.pure true, Or.inr rfl⟩

private def highFalse (_ : Unit) (a : Bool) : ℝ := if a then 0 else 1

example : expectedWelfare MaximalInRange.highTrue (minPointRule MaximalInRange.highTrue : PMF Bool) <
    expectedWelfare MaximalInRange.highTrue (minPointRule highFalse : PMF Bool) := by
  classical
  have h1 : (minPointRule MaximalInRange.highTrue : PMF Bool) = PMF.pure false := by
    have : MaximalInRange.highTrue () false ≤ MaximalInRange.highTrue () true := by
      norm_num [MaximalInRange.highTrue]
    simp [minPointRule, this]
  have h2 : (minPointRule highFalse : PMF Bool) = PMF.pure true := by
    have : ¬ highFalse () false ≤ highFalse () true := by
      norm_num [highFalse]
    simp [minPointRule, this]
  rw [h1, h2, expectedWelfare, expectedWelfare, expectation_pure, expectation_pure]
  norm_num [VCG.welfare, MaximalInRange.highTrue]

example : ¬ IsMaximalInDistributionalRange twoPointRange minPointRule := by
  classical
  intro h
  have hle := h.expectedWelfare_le MaximalInRange.highTrue highFalse
  have h1 : (minPointRule MaximalInRange.highTrue : PMF Bool) = PMF.pure false := by
    have : MaximalInRange.highTrue () false ≤ MaximalInRange.highTrue () true := by
      norm_num [MaximalInRange.highTrue]
    simp [minPointRule, this]
  have h2 : (minPointRule highFalse : PMF Bool) = PMF.pure true := by
    have : ¬ highFalse () false ≤ highFalse () true := by
      norm_num [highFalse]
    simp [minPointRule, this]
  rw [h1, h2, expectedWelfare, expectedWelfare, expectation_pure, expectation_pure] at hle
  norm_num [VCG.welfare, MaximalInRange.highTrue] at hle

end MathlibExtTest.GameTheory.MechanismDesign.MaximalInDistributionalRange
