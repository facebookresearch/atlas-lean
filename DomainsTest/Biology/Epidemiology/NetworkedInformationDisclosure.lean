/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NetworkedInformationDisclosure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Tests for the networked public-goods epidemic game, with benefits built from
`g α β γ x = α e^{-x} + β e^{-3x} + γ`.

`M1` has `bh = 1 - 2 e^{-x}`, `bl = 1 - e^{-x}` and `c = 1/2`; its unilateral effort is
`e₁(μ) = log (2 (1 + μ))`. `M3` (the same benefits with `c = 3`) has the first-order root
`log ((1 + μ)/3) < 0`, and `M4` (`bh = 1/4 - e^{-x}/2`, `bl = 1 - e^{-x}`, `c = 1/4`) has the
decreasing root `log (4 - 2 μ)`, so neither is a unilateral effort. `M2` has `bh = 1 - 2 e^{-x}` and
`bl = 1 - e^{-3x}/3`; at effort `0` and belief `1/2`, `𝒜(Δb) = -1`, `𝒫(b̄) = 11/5` and
`𝒜(b̄) = 5/3`, so
`𝓡 = -21/10` and `𝓡̃ = -44/15`.

With the prior `1/4` and the policy `(2/3, 1/4)` (signal probabilities `35/48`, `13/48`, posteriors
`8/35`, `4/13`): the expected aggregate effort of the selection with aggregate efforts `1` and `2`
is `61/48`; on the complete graph on two vertices, the selection with closed-neighbourhood efforts
`log 2` and `log 4` has expected safety `89/192`; `𝔼[e*]` for `e = μ²` is `29/455`; and
`𝔼[b(e_{ι_S}; ι)]` for `e = log (2 (1 + 2 μ))` is `555/952`. On the path `0 - 1 - 2`, the optimistic
and pessimistic aggregate-effort values are `2 𝔼[e₁]` and `𝔼[e₁]`, and the pessimistic safety
value is `1/2`. No model has equal benefits at the two levels or the marginal cost `0`. `M5`
(`bh = -e^{-x}`, `bl = 1 - e^{-x}`, `c = 1/2`) has the constant first-order root `log 2`, which is
not a unilateral effort. At belief `1/4` and effort `0`, `𝓡 = -51/22` and `𝓡̃ = -188/55`. -/

@[expose] public section

open Set
open scoped NNReal

namespace DomainsTest.Biology.Epidemiology.NetworkedInformationDisclosure

open Domains.Biology.Epidemiology.NetworkedInformationDisclosure
open MathlibExt.GameTheory.NetworkPublicGoods MathlibExt.GameTheory.BinaryPersuasion

/-- The test benefit `α e^{-x} + β e^{-3x} + γ`. -/
noncomputable def g (α β γ : ℝ) (x : ℝ) : ℝ :=
  α * Real.exp (-x) + β * Real.exp (-(3 * x)) + γ

theorem hasDerivAt_g (α β γ x : ℝ) : HasDerivAt (g α β γ) (g (-α) (-(3 * β)) 0 x) x := by
  have h1 := ((hasDerivAt_id x).neg.exp).const_mul α
  have h2 := ((((hasDerivAt_id x).const_mul 3).neg).exp).const_mul β
  have := (h1.add h2).add_const γ
  convert this using 1
  · funext y
    simp [g]
  · simp [g]
    ring

theorem deriv_g (α β γ : ℝ) : deriv (g α β γ) = g (-α) (-(3 * β)) 0 :=
  funext fun x => (hasDerivAt_g α β γ x).deriv

theorem g_zero (α β γ : ℝ) : g α β γ 0 = α + β + γ := by
  simp [g]

theorem g_log (α γ t : ℝ) (ht : 0 < t) : g α 0 γ (Real.log t) = α / t + γ := by
  simp [g, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

theorem contDiff_g (α β γ : ℝ) : ContDiff ℝ 3 (g α β γ) := by
  unfold g
  fun_prop

theorem strictMonoOn_g {α β γ : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) (h : α + β < 0) :
    StrictMonoOn (g α β γ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (hasDerivAt_g α β γ x).continuousAt.continuousWithinAt) fun x _ => ?_
  rw [deriv_g]
  simp only [g]
  have h1 := Real.exp_pos (-x)
  have h2 := Real.exp_pos (-(3 * x))
  rcases lt_or_eq_of_le hα with hα' | hα'
  · nlinarith [mul_pos (neg_pos.2 hα') h1, mul_nonneg (neg_nonneg.2 hβ) h2.le]
  · subst hα'
    nlinarith [mul_pos (neg_pos.2 (by linarith : β < 0)) h2]

theorem deriv2_g_neg {α β γ : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) (h : α + β < 0) (x : ℝ) :
    deriv^[2] (g α β γ) x < 0 := by
  change deriv (deriv (g α β γ)) x < 0
  rw [deriv_g, deriv_g]
  simp only [g]
  have h1 := Real.exp_pos (-x)
  have h2 := Real.exp_pos (-(3 * x))
  rcases lt_or_eq_of_le hα with hα' | hα'
  · nlinarith [mul_pos (neg_pos.2 hα') h1, mul_nonneg (neg_nonneg.2 hβ) h2.le]
  · subst hα'
    nlinarith [mul_pos (neg_pos.2 (by linarith : β < 0)) h2]

/-- `bh = 1 - 2 e^{-x}`, `bl = 1 - e^{-x}`, `c = 1/2`. -/
noncomputable def M1 : Model where
  bh := g (-2) 0 1
  bl := g (-1) 0 1
  c := 1 / 2
  c_pos := by norm_num
  contDiff_bh := contDiff_g _ _ _
  contDiff_bl := contDiff_g _ _ _
  strictMonoOn_bh := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  strictMonoOn_bl := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  deriv2_bh_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  deriv2_bl_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  bh_lt_bl x _ := by
    simp only [g]
    nlinarith [Real.exp_pos (-x)]

/-- The benefits of `M1` with `c = 3`. -/
noncomputable def M3 : Model := { M1 with c := 3, c_pos := by norm_num }

/-- `bh = 1 - 2 e^{-x}`, `bl = 1 - e^{-3x}/3`, `c = 1/2`. -/
noncomputable def M2 : Model where
  bh := g (-2) 0 1
  bl := g 0 (-1 / 3) 1
  c := 1 / 2
  c_pos := by norm_num
  contDiff_bh := contDiff_g _ _ _
  contDiff_bl := contDiff_g _ _ _
  strictMonoOn_bh := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  strictMonoOn_bl := strictMonoOn_g le_rfl (by norm_num) (by norm_num)
  deriv2_bh_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  deriv2_bl_neg x _ := deriv2_g_neg le_rfl (by norm_num) (by norm_num) x
  bh_lt_bl x hx := by
    simp only [g]
    have h1 : Real.exp (-(3 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith [hx])
    nlinarith [Real.exp_pos (-x), Real.exp_pos (-(3 * x))]

/-- `bh = 1/4 - e^{-x}/2`, `bl = 1 - e^{-x}`, `c = 1/4`. -/
noncomputable def M4 : Model where
  bh := g (-1 / 2) 0 (1 / 4)
  bl := g (-1) 0 1
  c := 1 / 4
  c_pos := by norm_num
  contDiff_bh := contDiff_g _ _ _
  contDiff_bl := contDiff_g _ _ _
  strictMonoOn_bh := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  strictMonoOn_bl := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  deriv2_bh_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  deriv2_bl_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  bh_lt_bl x hx := by
    simp only [g]
    have h1 : Real.exp (-x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [hx]
    nlinarith [Real.exp_pos (-x)]

example : M2.benefit true 0 = -1 ∧ M2.benefit false 0 = 2 / 3 := by
  simp only [Model.benefit, M2, g_zero]
  norm_num

example : M2.expectedBenefit (1 / 4) 0 = 1 / 4 := by
  simp only [Model.expectedBenefit, M2, g_zero]
  norm_num

/-- The unilateral effort of `M1`. -/
noncomputable def e₁ (μ : ℝ) : ℝ := Real.log (2 * (1 + μ))

theorem isUnilateralEffort_e₁ : M1.IsUnilateralEffort e₁ := by
  refine ⟨fun μ hμ => Real.log_nonneg (by linarith [hμ.1]), fun μ hμ => ?_, ?_⟩
  · have ht : 0 < 2 * (1 + μ) := by linarith [hμ.1]
    have h1 : (1 + μ) ≠ 0 := by linarith [hμ.1]
    simp only [M1, deriv_g, e₁]
    rw [show (-(3 * (0 : ℝ))) = 0 by norm_num, g_log _ _ _ ht, g_log _ _ _ ht]
    field_simp
    ring
  · intro μ hμ ν hν hμν
    exact Real.log_lt_log (by linarith [hμ.1]) (by linarith)

/-- The first-order root of `M3` is negative at `μ = 0`. -/
example : ¬ M3.IsUnilateralEffort (fun μ => Real.log ((1 + μ) / 3)) := by
  intro h
  have := h.nonneg 0 ⟨le_rfl, zero_le_one⟩
  have : Real.log ((1 + 0) / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- The first-order root of `M3` solves the first-order condition. -/
example (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    μ * deriv M3.bh (Real.log ((1 + μ) / 3)) + (1 - μ) * deriv M3.bl (Real.log ((1 + μ) / 3)) =
      M3.c := by
  have ht : 0 < (1 + μ) / 3 := by linarith [hμ.1]
  have h1 : (1 + μ) ≠ 0 := by linarith [hμ.1]
  simp only [M3, M1, deriv_g]
  rw [show (-(3 * (0 : ℝ))) = 0 by norm_num, g_log _ _ _ ht, g_log _ _ _ ht]
  field_simp
  ring

/-- The first-order root of `M4` decreases in `μ`. -/
example : ¬ M4.IsUnilateralEffort (fun μ => Real.log (4 - 2 * μ)) := by
  intro h
  have := h.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have : Real.log (4 - 2 * 1) < Real.log (4 - 2 * 0) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- The first-order root of `M4` solves the first-order condition. -/
example (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    μ * deriv M4.bh (Real.log (4 - 2 * μ)) + (1 - μ) * deriv M4.bl (Real.log (4 - 2 * μ)) =
      M4.c := by
  have ht : 0 < 4 - 2 * μ := by linarith [hμ.2]
  have h1 : 4 - 2 * μ ≠ 0 := ht.ne'
  have h2 : 4 - μ * 2 ≠ 0 := by linarith [hμ.2]
  simp only [M4, deriv_g]
  rw [show (-(3 * (0 : ℝ))) = 0 by norm_num, g_log _ _ _ ht, g_log _ _ _ ht]
  field_simp
  ring

/-- The shifted effort `e₁ + 1` violates the first-order condition. -/
example : ¬ M1.IsUnilateralEffort (fun μ => e₁ μ + 1) := by
  intro h
  have hfoc := h.foc 0 ⟨le_rfl, zero_le_one⟩
  have ht : (0 : ℝ) < 2 := by norm_num
  simp only [M1, deriv_g, e₁] at hfoc
  rw [show (-(3 * (0 : ℝ))) = 0 by norm_num] at hfoc
  simp only [g, zero_mul, add_zero, zero_add, one_mul, sub_zero] at hfoc
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)] at hfoc
  norm_num at hfoc

theorem absolutePrudence_M2 : absolutePrudence (M2.expectedBenefit (1 / 2)) 0 = 11 / 5 := by
  have hb : M2.expectedBenefit (1 / 2) = g (-1) (-1 / 6) 1 := by
    funext x
    simp only [Model.expectedBenefit, M2, g]
    ring
  rw [absolutePrudence, hb]
  simp only [deriv_g, g_zero]
  norm_num

theorem riskIndex_M2 : M2.riskIndex (fun _ => 0) (1 / 2) = -21 / 10 := by
  have hd : (fun x => M2.bh x - M2.bl x) = g (-2) (1 / 3) 0 := by
    funext x
    simp only [M2, g]
    ring
  rw [Model.riskIndex, absolutePrudence_M2, MathlibExt.Economics.Risk.absoluteRiskAversion, hd]
  simp only [deriv_g, g_zero]
  norm_num

example : M2.safetyRiskIndex (fun _ => 0) (1 / 2) = -44 / 15 := by
  have hd : (fun x => M2.bh x - M2.bl x) = g (-2) (1 / 3) 0 := by
    funext x
    simp only [M2, g]
    ring
  have hb : M2.expectedBenefit (1 / 2) = g (-1) (-1 / 6) 1 := by
    funext x
    simp only [Model.expectedBenefit, M2, g]
    ring
  rw [Model.safetyRiskIndex, absolutePrudence_M2, MathlibExt.Economics.Risk.absoluteRiskAversion,
    MathlibExt.Economics.Risk.absoluteRiskAversion, hd, hb]
  simp only [deriv_g, g_zero]
  norm_num

/-- The policy `(2/3, 1/4)`. -/
noncomputable def π₁ : Policy := ⟨2 / 3, 1 / 4, by norm_num, by norm_num⟩

theorem signalProb_π₁ : signalProb (1 / 4) π₁ true = 35 / 48 ∧
    signalProb (1 / 4) π₁ false = 13 / 48 := by
  simp only [signalProb, Fintype.sum_bool, stateProb, Policy.prob, π₁]
  norm_num

theorem posterior_π₁ :
    posterior (1 / 4) π₁ true = 8 / 35 ∧ posterior (1 / 4) π₁ false = 4 / 13 := by
  rw [posterior, posterior, signalProb_π₁.1, signalProb_π₁.2]
  simp only [Policy.prob, π₁]
  norm_num

/-- A selection with aggregate efforts `1` after `true` and `2` after `false`. -/
example : expectedAggregateEffort (1 / 4) π₁
    (fun s => if s then (![1, 0] : Fin 2 → ℝ≥0) else ![0, 2]) = 61 / 48 := by
  simp only [expectedAggregateEffort, aggregateEffort, Fintype.sum_bool, stateProb, Policy.prob,
    π₁, Fin.sum_univ_two]
  norm_num

example : expectedUnilateralEffort (fun μ => μ ^ 2) (1 / 4) π₁ = 29 / 455 := by
  simp only [expectedUnilateralEffort, Fintype.sum_bool, stateProb, Policy.prob, posterior_π₁.1,
    posterior_π₁.2]
  simp only [π₁]
  norm_num

example : expectedUnilateralSafety M1 (fun μ => Real.log (2 * (1 + 2 * μ))) (1 / 4) π₁ =
    555 / 952 := by
  simp only [expectedUnilateralSafety, Fintype.sum_bool, stateProb, Policy.prob, posterior_π₁.1,
    posterior_π₁.2, Model.benefit, M1]
  simp only [g_log _ _ _ (by norm_num : (0 : ℝ) < 2 * (1 + 2 * (8 / 35))),
    g_log _ _ _ (by norm_num : (0 : ℝ) < 2 * (1 + 2 * (4 / 13))), π₁]
  norm_num

/-- On the complete graph on two vertices, closed-neighbourhood efforts `log 2` and `log 4`. -/
example : expectedSafety (⊤ : SimpleGraph (Fin 2)) M1 (1 / 4) π₁
    (fun s => if s then ![(Real.log 2).toNNReal, 0] else ![0, (Real.log 4).toNNReal]) =
      89 / 192 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  simp only [expectedSafety, closedEffort_eq_sum_ite, Fintype.sum_bool, Fin.sum_univ_two,
    stateProb, Policy.prob, Model.benefit, M1, SimpleGraph.top_adj]
  simp [Real.coe_toNNReal _ h2, Real.coe_toNNReal _ h4, π₁]
  simp only [g_log _ _ _ (by norm_num : (0 : ℝ) < 2), g_log _ _ _ (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- The path `0 - 1 - 2`. -/
def P3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => i.val + 1 = j.val

instance : DecidableRel P3.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
    (SimpleGraph.fromRel_adj (fun i j : Fin 3 => i.val + 1 = j.val) a b).symm

theorem closedEffort_P3 (x : Fin 3 → ℝ≥0) :
    closedEffort P3 x 0 = x 0 + x 1 ∧ closedEffort P3 x 1 = x 0 + x 1 + x 2 ∧
      closedEffort P3 x 2 = x 1 + x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [closedEffort_eq_sum_ite, Fin.sum_univ_three] <;>
    simp [P3, SimpleGraph.fromRel_adj]

theorem indepNum_P3 : P3.indepNum = 2 := by
  have hS : P3.IsMaximumIndepSet {0, 2} := ⟨by decide, by decide⟩
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum _ hS]
  rfl

theorem isTight_P3 : IsTight P3 1 (![0, 1, 0] : Fin 3 → ℝ≥0) := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_P3 (![0, 1, 0] : Fin 3 → ℝ≥0)
  intro k
  fin_cases k <;> simp [h0, h1, h2]

theorem minAggregateEffort_P3 : minAggregateEffort P3 = 1 := by
  have hleast : IsLeast (aggregateEffort '' {x | IsComplementary P3 1 x}) 1 := by
    refine ⟨⟨_, isTight_P3.isComplementary, ?_⟩, ?_⟩
    · simp [aggregateEffort, Fin.sum_univ_three]
    · rintro _ ⟨x, hx, rfl⟩
      have := aggregateEffort_le_of_isTight one_pos isTight_P3 hx
      simpa [aggregateEffort, Fin.sum_univ_three] using this
  have := (isLeast_aggregateEffort (G := P3) 1).unique hleast
  simpa using this

/-- The equilibrium after each signal is the specialized profile of `{1}` at `e₁(μₛ)`. -/
example : IsEquilibriumSelection P3 M1 (1 / 4) π₁
    (fun s => specializedProfile (e₁ (posterior (1 / 4) π₁ s)).toNNReal {1}) := by
  intro s
  rw [isUnilateralEffort_e₁.isNash_iff M1 (posterior_mem_Icc (by norm_num) s)]
  exact isComplementary_specializedProfile ⟨by decide, fun v => by fin_cases v <;> decide⟩

/-- The effort at the prior is not an equilibrium after the signal `true`. -/
example : ¬ IsEquilibriumSelection P3 M1 (1 / 4) π₁
    (fun _ => specializedProfile (e₁ (1 / 4)).toNNReal {1}) := by
  intro h
  have h1 := (isUnilateralEffort_e₁.isNash_iff M1
    (posterior_mem_Icc (by norm_num) true) _).1 (h true)
  rw [posterior_π₁.1] at h1
  have hpos : (0 : ℝ) < e₁ (1 / 4) := Real.log_pos (by norm_num)
  have hne : specializedProfile (e₁ (1 / 4)).toNNReal {1} 1 ≠ 0 := by
    simp only [specializedProfile, Finset.mem_singleton_self, ↓reduceIte]
    exact (Real.toNNReal_pos.2 hpos).ne'
  have h2 := (h1 1).2.resolve_left hne
  have hcard : (P3.neighborFinset 1 ∩ {1}).card = 0 := by decide
  have h3 : closedEffort P3 (specializedProfile (e₁ (1 / 4)).toNNReal {1}) 1 = e₁ (1 / 4) := by
    rw [closedEffort_specializedProfile, hcard]
    simp only [Finset.mem_singleton_self, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
    exact Real.coe_toNNReal _ hpos.le
  rw [h3, Real.coe_toNNReal (e₁ (8 / 35)) (Real.log_nonneg (by norm_num))] at h2
  have : e₁ (8 / 35) < e₁ (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

example : optimisticEffortValue P3 M1 (1 / 4) π₁ = 2 * expectedUnilateralEffort e₁ (1 / 4) π₁ := by
  rw [optimisticEffortValue, ((equilibrium_objectives P3 M1 isUnilateralEffort_e₁
    (by norm_num) π₁).1).csSup_eq, indepNum_P3]
  norm_num

example : pessimisticEffortValue P3 M1 (1 / 4) π₁ = expectedUnilateralEffort e₁ (1 / 4) π₁ := by
  rw [pessimisticEffortValue, ((equilibrium_objectives P3 M1 isUnilateralEffort_e₁
    (by norm_num) π₁).2.2.1).csInf_eq, minAggregateEffort_P3, one_mul]

example : pessimisticSafetyValue P3 M1 (1 / 4) π₁ = 1 / 2 := by
  rw [pessimisticSafetyValue, ((equilibrium_objectives P3 M1 isUnilateralEffort_e₁
    (by norm_num) π₁).2.2.2.2 ⟨0⟩ ⟨_, isTight_P3⟩).csInf_eq]
  simp only [expectedUnilateralSafety, Fintype.sum_bool, stateProb, Policy.prob, posterior_π₁.1,
    posterior_π₁.2, Model.benefit, M1, e₁]
  simp only [g_log _ _ _ (by norm_num : (0 : ℝ) < 2 * (1 + 8 / 35)),
    g_log _ _ _ (by norm_num : (0 : ℝ) < 2 * (1 + 4 / 13)), π₁]
  norm_num

/-- The high level is strictly less safe: no model has equal benefits at the two levels. -/
example : ¬ ∃ M : Model, M.bh = g (-1) 0 1 ∧ M.bl = g (-1) 0 1 := by
  rintro ⟨M, hh, hl⟩
  have h := M.bh_lt_bl 0 le_rfl
  rw [hh, hl] at h
  exact lt_irrefl _ h

/-- Effort is costly: no model has the marginal cost `0`. -/
example : ¬ ∃ M : Model, M.c = 0 := fun ⟨M, hc⟩ => M.c_pos.ne' hc

/-- `bh = -e^{-x}`, `bl = 1 - e^{-x}`, `c = 1/2`: the two marginal benefits are equal. -/
noncomputable def M5 : Model where
  bh := g (-1) 0 0
  bl := g (-1) 0 1
  c := 1 / 2
  c_pos := by norm_num
  contDiff_bh := contDiff_g _ _ _
  contDiff_bl := contDiff_g _ _ _
  strictMonoOn_bh := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  strictMonoOn_bl := strictMonoOn_g (by norm_num) le_rfl (by norm_num)
  deriv2_bh_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  deriv2_bl_neg x _ := deriv2_g_neg (by norm_num) le_rfl (by norm_num) x
  bh_lt_bl x _ := by
    simp only [g]
    linarith

/-- The constant effort `log 2` solves the first-order condition of `M5` at every belief. -/
example (μ : ℝ) : μ * deriv M5.bh (Real.log 2) + (1 - μ) * deriv M5.bl (Real.log 2) = M5.c := by
  simp only [M5, deriv_g]
  rw [show (-(3 * (0 : ℝ))) = 0 by norm_num, g_log _ _ _ (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The constant first-order root `log 2` of `M5` is not strictly increasing. -/
example : ¬ M5.IsUnilateralEffort (fun _ => Real.log 2) := by
  intro h
  have := h.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  exact lt_irrefl _ this

/-- At belief `1/4` and effort `0` (the effort `μ - 1/4` at `μ = 1/4`), `𝒫(b̄) = 29/11` and
`𝒜(b̄) = 11/5`, so `𝓡 = -51/22` and `𝓡̃ = -188/55`. -/
example : M2.riskIndex (fun μ => μ - 1 / 4) (1 / 4) = -51 / 22 ∧
    M2.safetyRiskIndex (fun μ => μ - 1 / 4) (1 / 4) = -188 / 55 := by
  have hd : (fun x => M2.bh x - M2.bl x) = g (-2) (1 / 3) 0 := by
    funext x
    simp only [M2, g]
    ring
  have hb : M2.expectedBenefit (1 / 4) = g (-1 / 2) (-1 / 4) 1 := by
    funext x
    simp only [Model.expectedBenefit, M2, g]
    ring
  simp only [Model.riskIndex, Model.safetyRiskIndex, absolutePrudence,
    MathlibExt.Economics.Risk.absoluteRiskAversion, hd, hb, deriv_g, sub_self, g_zero]
  norm_num

end DomainsTest.Biology.Epidemiology.NetworkedInformationDisclosure
