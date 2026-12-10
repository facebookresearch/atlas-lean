/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.NoisyCheapTalk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Noisy cheap talk: babbling and the bias `1/10`

* Babbling, in which the sender always sends `0` and the receiver always takes `1/2`, is an
  equilibrium of the Crawford–Sobel model for every bias, so its equilibria exist.
* For the bias `b = 1/10` of the source's Example 1, which is not `1/(2N²)` for any `N`,
  `noisyTalk_paretoSuperior` gives small noise levels with an equilibrium better for both players
  than every Crawford–Sobel equilibrium, babbling included.
-/

@[expose] public section

namespace DomainsTest.Economics.NoisyCheapTalk

open MeasureTheory ProbabilityTheory Set Domains.Economics.NoisyCheapTalk

/-- The babbling strategy: every type sends the message `0`. -/
noncomputable def babbling : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac 0)

instance : IsMarkovKernel babbling := by
  unfold babbling
  infer_instance

theorem integral_unif_id : ∫ θ, θ ∂unif = 1 / 2 := by
  rw [unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

/-- Babbling, with the receiver's action `1/2`, is an equilibrium of the Crawford–Sobel model. -/
theorem isEquilibrium_babbling (b : ℝ) : IsEquilibrium b 0 babbling fun _ => 1 / 2 where
  isMarkovKernel := inferInstance
  messages θ := by
    simp only [babbling, Kernel.const_apply]
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
    simp
  measurable := measurable_const
  mem_Icc _ _ := by norm_num
  sender _ _ := Filter.Eventually.of_forall fun _ _ _ => le_rfl
  bayes B hB := by
    have hlaw : law 0 babbling = unif.prod (Measure.dirac 0) := by
      simp [law, babbling, Measure.compProd_const]
    have hsnd : ∀ᵐ p ∂unif.prod (Measure.dirac (0 : ℝ)),
        p ∈ (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod (measurableSet_singleton 0))]
      refine Filter.Eventually.of_forall fun θ => ?_
      rw [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨mem_univ _, rfl⟩
    rw [hlaw]
    by_cases h0 : (0 : ℝ) ∈ B
    · have hid : Integrable (fun θ : ℝ => θ - 1 / 2) unif :=
        (continuous_id.sub continuous_const).integrableOn_Icc
      rw [Measure.restrict_eq_self_of_ae_mem (hsnd.mono fun p hp => by
          have : p.2 = 0 := hp.2
          simpa [mem_preimage, this] using h0),
        integral_prod _ (hid.comp_fst _)]
      simp only [integral_const, probReal_univ, one_smul]
      have hid' : Integrable (fun θ : ℝ => θ) unif := continuous_id.integrableOn_Icc
      rw [integral_sub hid' (integrable_const _), integral_unif_id, integral_const]
      simp
    · have hnull : unif.prod (Measure.dirac (0 : ℝ)) (Prod.snd ⁻¹' B) = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (hsnd.mono fun p hp => by
          have : p.2 = 0 := hp.2
          simpa [mem_preimage, this] using h0)
      rw [Measure.restrict_eq_zero.2 hnull, integral_zero_measure]

/-! ### Truth-telling is no equilibrium -/

-- Truth-telling: every type sends itself, types outside `[0, 1]` the nearest message.
noncomputable def truthful : Kernel ℝ ℝ :=
  Kernel.deterministic (fun θ => max 0 (min θ 1))
    (measurable_const.max (measurable_id.min measurable_const))

/-- With a positive bias, truth-telling with a receiver who believes every message is no
equilibrium of the Crawford–Sobel model: the type `0` gains by exaggerating. -/
theorem not_isEquilibrium_truthful {b : ℝ} (hb : 0 < b) : ¬ IsEquilibrium b 0 truthful id := by
  intro h
  have h0 := h.sender 0 ⟨le_rfl, zero_le_one⟩
  rw [truthful, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure] at h0
  have h1 := h0 (min b 1) ⟨le_min hb.le zero_le_one, min_le_right _ _⟩
  have hc : 0 < min b 1 := lt_min hb one_pos
  have hcb : min b 1 ≤ b := min_le_left _ _
  simp only [id, min_eq_left zero_le_one, max_self] at h1
  nlinarith [mul_pos hc hb]

/-! ### A two-step equilibrium -/

-- Example 1's two-step partition for the bias `1/10`: the types up to `3/10` send `0`, the
-- others `1`, and the receiver takes the midpoints `3/20` and `13/20`.
noncomputable def twoStepMessage (θ : ℝ) : ℝ := if θ ≤ 3 / 10 then 0 else 1

noncomputable def twoStepAction (m : ℝ) : ℝ := if m ≤ 1 / 2 then 3 / 20 else 13 / 20

theorem measurable_twoStepMessage : Measurable twoStepMessage :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem measurable_twoStepAction : Measurable twoStepAction :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

noncomputable def twoStep : Kernel ℝ ℝ :=
  Kernel.deterministic twoStepMessage measurable_twoStepMessage

theorem setIntegral_sub_midpoint {a c : ℝ} (hac : a ≤ c) :
    ∫ θ in Ioc a c, (θ - (a + c) / 2) = 0 := by
  rw [← intervalIntegral.integral_of_le hac,
    intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => (a + c) / 2)
      (continuous_id.intervalIntegrable a c) intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The two-step partition is an equilibrium of the Crawford–Sobel model for the bias `1/10`. -/
theorem isEquilibrium_twoStep : IsEquilibrium (1 / 10) 0 twoStep twoStepAction where
  isMarkovKernel := by
    unfold twoStep
    infer_instance
  messages θ := by
    rw [twoStep, Kernel.deterministic_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem]
    unfold twoStepMessage
    split_ifs <;> norm_num
  measurable := measurable_twoStepAction
  mem_Icc m _ := by
    unfold twoStepAction
    split_ifs <;> norm_num
  sender θ hθ := by
    rw [twoStep, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    intro m' _
    unfold twoStepMessage twoStepAction
    split_ifs <;> nlinarith [hθ.1, hθ.2]
  bayes B hB := by
    have hg : Measurable fun θ : ℝ => (θ, twoStepMessage θ) :=
      measurable_id.prodMk measurable_twoStepMessage
    have hlaw : law 0 twoStep = unif.map fun θ => (θ, twoStepMessage θ) := by
      simp [law, twoStep, Measure.compProd_deterministic]
    rw [hlaw, setIntegral_map (f := fun p : ℝ × ℝ => p.1 - twoStepAction p.2) (measurable_snd hB)
      (measurable_fst.sub (measurable_twoStepAction.comp measurable_snd)).aestronglyMeasurable
      hg.aemeasurable, unif]
    change ∫ θ in twoStepMessage ⁻¹' B, θ - twoStepAction (twoStepMessage θ) ∂volume.restrict
      (Icc 0 1) = 0
    rw [Measure.restrict_restrict (measurable_twoStepMessage hB), inter_comm,
      ← setIntegral_indicator (measurable_twoStepMessage hB)]
    -- On `[0, 3/10]` the integrand is `θ - 3/20` or `0`, on `(3/10, 1]` it is `θ - 13/20` or `0`.
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 (3 / 10) ∪ Ioc (3 / 10) 1 := by
      rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)]
    have hint : IntegrableOn (fun θ : ℝ => (twoStepMessage ⁻¹' B).indicator
        (fun θ => θ - twoStepAction (twoStepMessage θ)) θ) (Icc 0 1) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        (((measurable_id.sub (measurable_twoStepAction.comp
          measurable_twoStepMessage)).indicator
            (measurable_twoStepMessage hB)).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun θ hθ => ?_))
      rw [Real.norm_eq_abs]
      by_cases hθB : θ ∈ twoStepMessage ⁻¹' B
      · rw [Set.indicator_of_mem hθB, abs_le]
        unfold twoStepMessage twoStepAction
        split_ifs <;> constructor <;> norm_num at * <;> linarith [hθ.1, hθ.2]
      · rw [Set.indicator_of_notMem hθB, abs_zero]
        exact zero_le_one
    have hdisj : Disjoint (Icc (0 : ℝ) (3 / 10)) (Ioc (3 / 10) 1) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h1.2 h2.1
    rw [hsplit, setIntegral_union hdisj
      measurableSet_Ioc (hint.mono_set (by rw [hsplit]; exact subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact subset_union_right))]
    have e1 : ∫ θ in Icc (0 : ℝ) (3 / 10), (twoStepMessage ⁻¹' B).indicator
        (fun θ => θ - twoStepAction (twoStepMessage θ)) θ = 0 := by
      by_cases h0 : (0 : ℝ) ∈ B
      · rw [setIntegral_congr_fun measurableSet_Icc (g := fun θ => θ - (0 + 3 / 10) / 2)
          fun θ hθ => by
            have hm : twoStepMessage θ = 0 := by simp [twoStepMessage, hθ.2]
            rw [Set.indicator_of_mem (show θ ∈ twoStepMessage ⁻¹' B by
              simpa [mem_preimage, hm] using h0)]
            simp only [hm, twoStepAction]
            norm_num]
        rw [integral_Icc_eq_integral_Ioc]
        exact setIntegral_sub_midpoint (by norm_num)
      · refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => Set.indicator_of_notMem ?_ _
        have hm : twoStepMessage θ = 0 := by simp [twoStepMessage, hθ.2]
        simpa [mem_preimage, hm] using h0
    have e2 : ∫ θ in Ioc (3 / 10 : ℝ) 1, (twoStepMessage ⁻¹' B).indicator
        (fun θ => θ - twoStepAction (twoStepMessage θ)) θ = 0 := by
      by_cases h1 : (1 : ℝ) ∈ B
      · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun θ => θ - (3 / 10 + 1) / 2)
          fun θ hθ => by
            have hm : twoStepMessage θ = 1 := by simp [twoStepMessage, not_le.2 hθ.1]
            rw [Set.indicator_of_mem (show θ ∈ twoStepMessage ⁻¹' B by
              simpa [mem_preimage, hm] using h1)]
            simp only [hm, twoStepAction]
            norm_num]
        exact setIntegral_sub_midpoint (by norm_num)
      · refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => Set.indicator_of_notMem ?_ _
        have hm : twoStepMessage θ = 1 := by simp [twoStepMessage, not_le.2 hθ.1]
        simpa [mem_preimage, hm] using h1
    rw [e1, e2, add_zero]

/-- Babbling gives the receiver a payoff of $-1/12$, the negative of the type variance. -/
theorem payoffR_babbling : payoffR 0 babbling (fun _ => 1 / 2) = -1 / 12 := by
  have hlaw : law 0 babbling = unif.prod (Measure.dirac 0) := by
    simp [law, babbling, Measure.compProd_const]
  have hsq : Integrable (fun θ : ℝ => -(θ - 1 / 2) ^ 2) unif :=
    ((continuous_id.sub continuous_const).pow 2).neg.integrableOn_Icc
  rw [payoffR, hlaw, integral_prod _ (hsq.comp_fst _)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right (fun θ => θ ^ 2),
    integral_pow]
  norm_num

theorem bias_ne : ∀ N : ℕ, 1 < N → (1 / 10 : ℝ) ≠ 1 / (2 * N ^ 2) := by
  intro N hN h
  have hN2 : (0 : ℝ) < 2 * N ^ 2 := by positivity
  field_simp at h
  have h5 : (N : ℝ) ^ 2 = 5 := by linarith
  have h5' : N ^ 2 = 5 := by exact_mod_cast h5
  rcases (show N ≤ 2 ∨ 3 ≤ N by omega) with h2 | h3
  · nlinarith
  · nlinarith

/-- At bias $1/10$, every sufficiently small positive noise level admits an equilibrium with
receiver payoff above the babbling payoff. -/
example : ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ σ ρ, IsEquilibrium (1 / 10) ε σ ρ ∧
    -1 / 12 < payoffR ε σ ρ := by
  obtain ⟨ε₀, hε₀, -, h⟩ := (noisyTalk_paretoSuperior (b := 1 / 10) (by norm_num)).2 (by norm_num)
    bias_ne
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨σ, ρ, hσρ, hbest⟩ := h ε hε
  refine ⟨σ, ρ, hσρ, ?_⟩
  rw [← payoffR_babbling]
  exact (hbest _ _ (isEquilibrium_babbling _)).1

/-- In babbling, the sender's payoff is the receiver's minus `b²`. -/
example (b : ℝ) (hb : 0 < b) :
    payoffS b 0 babbling (fun _ => 1 / 2) = -1 / 12 - b ^ 2 := by
  rw [(noisyTalk_paretoSuperior hb).1 0 ⟨le_rfl, zero_lt_one⟩ _ _ (isEquilibrium_babbling b),
    payoffR_babbling]

end DomainsTest.Economics.NoisyCheapTalk
