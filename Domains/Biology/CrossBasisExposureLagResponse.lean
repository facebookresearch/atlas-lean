/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.Fintype.Prod

/-!
# Cross-basis exposure–lag–response model for disease incidence

Tensor-product responses, exposure-history cross-bases, delayed effects, and reference
contrasts. The theorem derives the population offset and negative-binomial mean, the
cross-basis expansion and coefficient linearity, relative risks, cumulative contrasts,
and the linear-exposure and indicator-lag specializations under the stated model hypotheses.

Source: R. Lowe, A. Gasparrini, C. J. Van Meerbeeck et al., "Nonlinear and delayed impacts
of climate on dengue risk in Barbados: A modelling study", PLoS Medicine 15 (2018),
e1002613, Methods ("Model framework", "Exposure–lag–response model"), Eq. (1),
https://doi.org/10.1371/journal.pmed.1002613.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.CrossBasisExposureLagResponseWanted

/-- Tensor-product exposure–lag response, with general exposure and lag bases. -/
noncomputable def response (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (u : ℝ) (l : Fin (L + 1)) : ℝ :=
  ∑ j, ∑ k, θ j k * b j u * c k l

/-- Cross-basis variables; integer time includes the exposure history before month one. -/
noncomputable def crossBasis (J K L : ℕ) (b : Fin J → ℝ → ℝ)
    (c : Fin K → Fin (L + 1) → ℝ) (x : ℤ → ℝ)
    (t : ℤ) (j : Fin J) (k : Fin K) : ℝ :=
  ∑ l : Fin (L + 1), b j (x (t - (l.val : ℤ))) * c k l

/-- The delayed contribution, summed over lag zero through the maximum lag. -/
noncomputable def delayedEffect (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (x : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ l : Fin (L + 1), response J K L θ b c (x (t - (l.val : ℤ))) l

/-- The log-rate contrast at one lag relative to a fixed reference exposure. -/
noncomputable def lagContrast (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (u u₀ : ℝ) (l : Fin (L + 1)) : ℝ :=
  response J K L θ b c u l - response J K L θ b c u₀ l

/-- The cumulative log-rate contrast for an exposure held fixed over all lags. -/
noncomputable def cumulativeContrast (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (u u₀ : ℝ) : ℝ :=
  ∑ l : Fin (L + 1), lagContrast J K L θ b c u u₀ l

private theorem delayedEffect_eq_crossBasis (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (x : ℤ → ℝ) (t : ℤ) :
    delayedEffect J K L θ b c x t =
      ∑ j, ∑ k, θ j k * crossBasis J K L b c x t j k := by
  simp only [delayedEffect, response, crossBasis, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem lagContrast_eq_sum (J K L : ℕ) (θ : Fin J → Fin K → ℝ)
    (b : Fin J → ℝ → ℝ) (c : Fin K → Fin (L + 1) → ℝ)
    (u u₀ : ℝ) (l : Fin (L + 1)) :
    lagContrast J K L θ b c u u₀ l =
      ∑ j, ∑ k, θ j k * (b j u - b j u₀) * c k l := by
  simp only [lagContrast, response, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The cross-basis exposure–lag–response model for monthly disease incidence.
Month `t : Fin T` represents month `t.val + 1`; population `P` is measured in units
of 100,000 people. Counts have the negative-binomial conditional law with mean `μ = Pρ`.
The positive real parameter `κ` uses the size convention, with variance `μ + μ² / κ`.
Positive populations and rates give the population-offset log identity.

The log rate contains an intercept, calendar-month seasonal effects, exchangeable
interannual effects indexed by `season`, other covariates, and the delayed exposure effect.
The seasonal random walk is specified by a common conditional law `ν` for each successive
increment given all preceding calendar-month effects; its innovation distribution and
initial law are left unspecified. Exchangeability is invariance of the entire interannual
joint law under permutations. No independence between counts, exposures, and the two
families of random effects is imposed beyond the stated seasonal random-walk condition.

The delayed effect expands into `J * K` cross-basis variables and the log rate is linear
in the coefficients. The conclusions include reference contrasts, incidence-scale relative
risks, cumulative contrasts, the linear-exposure distributed-lag specialization, and the
indicator-lag specialization with arbitrary coefficients at each lag. Bases are general;
natural cubic splines are permitted examples. Measurability and positive parameter domains
make the probability and logarithmic clauses meaningful.

Source: R. Lowe, A. Gasparrini, C. J. Van Meerbeeck et al., "Nonlinear and delayed impacts
of climate on dengue risk in Barbados: A modelling study", PLoS Medicine 15 (2018),
e1002613, Methods ("Model framework", "Exposure–lag–response model"), Eq. (1),
https://doi.org/10.1371/journal.pmed.1002613. -/
public theorem crossBasisExposureLagResponse
    (Ω : Type*) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (T S J K L : ℕ) (hJ : 0 < J) (hK : 0 < K)
    (θ : Fin J → Fin K → ℝ) (b : Fin J → ℝ → ℝ)
    (c : Fin K → Fin (L + 1) → ℝ) (x : ℤ → ℝ)
    (P : Fin T → ℝ) (ρ μ : Fin T → Ω → ℝ) (y : Fin T → Ω → ℕ)
    (κ α : ℝ) (a : ℕ → Ω → ℝ) (v : Fin S → Ω → ℝ)
    (season : Fin T → Fin S) (covariates : Fin T → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hP : ∀ t, 0 < P t) (hρ : ∀ t, ∀ᵐ ω ∂prob, 0 < ρ t ω) (hκ : 0 < κ)
    (hρ_measurable : ∀ t, Measurable (ρ t))
    (hμ_measurable : ∀ t, Measurable (μ t))
    (hy_measurable : ∀ t, Measurable (y t))
    (ha_measurable : ∀ m, m < 12 → Measurable (a m))
    (hv_measurable : ∀ s, Measurable (v s))
    (hmean : ∀ t, μ t =ᵐ[prob] fun ω => P t * ρ t ω)
    (hcount : ∀ t, condDistrib (y t) (μ t) prob =ᵐ[prob.map (μ t)]
      fun z => negBinomialMeasure κ z)
    (hseasonal : ∀ m : Fin 11,
      condDistrib (fun ω => a (m.val + 1) ω - a m.val ω)
        (fun ω => fun i : Fin (m.val + 1) => a i.val ω) prob
        =ᵐ[prob.map (fun ω => fun i : Fin (m.val + 1) => a i.val ω)] fun _ => ν)
    (hinterannual : ∀ e : Equiv.Perm (Fin S),
      IdentDistrib (fun ω s => v (e s) ω) (fun ω s => v s ω) prob prob)
    (hlogRate : ∀ t, ∀ᵐ ω ∂prob, Real.log (ρ t ω) =
      α + a (t.val % 12) ω + v (season t) ω + covariates t +
        delayedEffect J K L θ b c x ((t.val : ℤ) + 1)) :
    (∀ t, ∀ᵐ ω ∂prob,
      0 < μ t ω ∧
      Real.log (μ t ω) = Real.log (P t) + Real.log (ρ t ω) ∧
      IsProbabilityMeasure (negBinomialMeasure κ (μ t ω)) ∧
      (∫ n : ℕ, (n : ℝ) ∂negBinomialMeasure κ (μ t ω)) = μ t ω ∧
      Real.log (ρ t ω) = α + a (t.val % 12) ω + v (season t) ω + covariates t +
        ∑ j, ∑ k, θ j k * crossBasis J K L b c x ((t.val : ℤ) + 1) j k) ∧
    (∀ t : ℤ, delayedEffect J K L θ b c x t =
      ∑ j, ∑ k, θ j k * crossBasis J K L b c x t j k) ∧
    (∀ (θ₁ θ₂ : Fin J → Fin K → ℝ) (r : ℝ) (t : ℤ),
      delayedEffect J K L (fun j k => θ₁ j k + r * θ₂ j k) b c x t =
        delayedEffect J K L θ₁ b c x t + r * delayedEffect J K L θ₂ b c x t) ∧
    Fintype.card (Fin J × Fin K) = J * K ∧
    (∀ u u₀ : ℝ, ∀ l : Fin (L + 1),
      lagContrast J K L θ b c u u₀ l =
        ∑ j, ∑ k, θ j k * (b j u - b j u₀) * c k l) ∧
    (∀ (u u₀ q : ℝ) (l : Fin (L + 1)),
      Real.exp (lagContrast J K L θ b c u u₀ l) =
        Real.exp (q + response J K L θ b c u l) /
          Real.exp (q + response J K L θ b c u₀ l)) ∧
    (∀ u u₀ : ℝ, cumulativeContrast J K L θ b c u u₀ =
      ∑ j, ∑ k, θ j k * (b j u - b j u₀) * ∑ l : Fin (L + 1), c k l) ∧
    (∀ (θ₁ : Fin 1 → Fin K → ℝ) (t : ℤ),
      delayedEffect 1 K L θ₁ (fun _ u => u) c x t =
        ∑ l : Fin (L + 1), x (t - (l.val : ℤ)) * ∑ k, θ₁ 0 k * c k l) ∧
    (∀ (θᵢ : Fin J → Fin (L + 1) → ℝ) (u : ℝ) (l : Fin (L + 1)),
      response J (L + 1) L θᵢ b (fun k r => if k = r then 1 else 0) u l =
        ∑ j, θᵢ j l * b j u) ∧
    (∀ (t : ℤ) (j : Fin J) (k : Fin (L + 1)),
      crossBasis J (L + 1) L b (fun k r => if k = r then 1 else 0) x t j k =
        b j (x (t - (k.val : ℤ))))
    := by
  have _ := And.intro hJ <| And.intro hK <| And.intro hρ_measurable <|
    And.intro hμ_measurable <| And.intro hy_measurable <| And.intro ha_measurable <|
    And.intro hv_measurable <| And.intro hcount <| And.intro hseasonal hinterannual
  refine ⟨?_, delayedEffect_eq_crossBasis J K L θ b c x, ?_, ?_,
    lagContrast_eq_sum J K L θ b c, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    filter_upwards [hρ t, hmean t, hlogRate t] with ω hρ' hmean' hlog'
    have hμ' : 0 < μ t ω := by
      rw [hmean']
      exact mul_pos (hP t) hρ'
    refine ⟨hμ', ?_, isProbabilityMeasure_negBinomialMeasure hκ hμ'.le,
      integral_negBinomialMeasure hκ hμ'.le, ?_⟩
    · rw [hmean', Real.log_mul (hP t).ne' hρ'.ne']
    · simpa only [delayedEffect_eq_crossBasis] using hlog'
  · intro θ₁ θ₂ r t
    simp only [delayedEffect_eq_crossBasis, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  · simp only [Fintype.card_prod, Fintype.card_fin]
  · intro u u₀ q l
    rw [← Real.exp_sub]
    congr 1
    unfold lagContrast
    ring
  · intro u u₀
    simp only [cumulativeContrast, lagContrast_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  · intro θ₁ t
    simp only [delayedEffect, response, Fin.sum_univ_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro θᵢ u l
    simp [response, mul_ite]
  · intro t j k
    simp [crossBasis, mul_ite]

end WantedExt.Biology.CrossBasisExposureLagResponseWanted
