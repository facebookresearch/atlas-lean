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

/-- Babbling gives the receiver `-1/12`, the variance of the type. -/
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

/-- With the bias `1/10`, small noise gives an equilibrium better for both players than every
Crawford–Sobel equilibrium, in particular than babbling. -/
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
