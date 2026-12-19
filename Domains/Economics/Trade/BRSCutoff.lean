/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Free entry pins down the cutoff in the Bernard–Redding–Schott model

In the Bernard–Redding–Schott model, a firm of productivity `φ` in industry `i` earns, once the
zero-profit cutoff `φ*` is imposed, profit `w f ((φ/φ*)^(σ−1) − 1)`, where `w` is the industry's
cost index. Because the source assumes that entry and production use factors with the same
intensity, the same `w` scales the entry cost: free entry says that the expected discounted profit
of an entrant equals `w f_e`. Dividing by `w`, the cutoff solves
`(f/δ) ∫_{φ*}^∞ ((φ/φ*)^(σ−1) − 1) dG(φ) = f_e`, which involves no factor rewards. With the model
parameters and the productivity law unchanged, an active industry under autarky and under costless
free trade gives this same equation; this is not an invariance to costly trade, to changed
parameters, or to different factor intensities of entry and production.

This module formalizes, for an arbitrary productivity measure `μ` on `ℝ` with
`∫_{(0,∞)} φ^(σ−1) dμ < ∞` and `σ > 1`:

* `profit_eq`: the zero-profit normalization turns profit into `w f ((φ/φ*)^(σ−1) − 1)`.
* `freeEntry_iff`: free entry, `(1/δ) ∫_{(φ*,∞)} profit dμ = w f_e` with `w ≠ 0` (economically
  `w > 0`), is equivalent to `entryValue μ f δ σ φ* = f_e`, which does not involve `w`.
* `entryValue_lt`: the entry value `(f/δ) ∫_{(c,∞)} ((φ/c)^(σ−1) − 1) dμ` is strictly decreasing in
  `c > 0` wherever it is positive.
* `cutoff_unique`: hence the free-entry equation has at most one positive solution for `f_e > 0`,
  so any cutoff solving it depends only on `f`, `f_e`, `δ`, `σ` and the productivity law.

The theorems cancel the cost index and compare solutions of the common equation; they do not
establish that either trade regime has an equilibrium. That a solution exists (continuity of the
entry value and its limits at `0` and `∞`) is stated as a wanted theorem in
`WantedExt.Economics.BRSCutoffWanted`, not proved here.

## References

* A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous firms",
  CEP Discussion Paper 643 (2004), https://cep.lse.ac.uk/pubs/download/dp0643.pdf: equations
  (11)–(13) and the paragraph after (13) (equal factor intensity of entry and production),
  Appendix A1 (equation (8) as the zero-profit condition, and the existence argument), and
  Appendix A4 with Proposition 4(a) (the cutoff is unchanged from autarky to costless free trade).
  Published in Review of Economic Studies 74(1) (2007), 31–66, whose subsection numbering was not
  checked here.
-/

open MeasureTheory Set Real

namespace Domains.Economics.Trade.BRSCutoff

/-- **The zero-profit normalization.** If revenue is `r* (φ/φ*)^(σ−1)` and the cutoff earns zero
profit, `r*/σ = w f`, then profit `r/σ − w f` is `w f ((φ/φ*)^(σ−1) − 1)`.

Derived here.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), Appendix A1, equation (8) (the
zero-profit cutoff condition). -/
theorem profit_eq {σ w f rstar : ℝ} (hzero : rstar / σ = w * f) (φ c : ℝ) :
    rstar * (φ / c) ^ (σ - 1) / σ - w * f = w * f * ((φ / c) ^ (σ - 1) - 1) := by
  rw [mul_div_right_comm, hzero]
  ring

/-- The entry value `(f/δ) ∫_{(c,∞)} ((φ/c)^(σ−1) − 1) dμ` of a productivity cutoff `c`.

Under the module's assumptions (`σ > 1`, `c > 0`, `φ^(σ−1)` integrable on `(0, ∞)`) the integrand
is integrable on `(c, ∞)`. Outside them the Bochner integral of a nonintegrable integrand is
totalized to `0`, which is not an economic expectation.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), equation (13) (the free-entry
condition in terms of the cutoff). -/
noncomputable def entryValue (μ : Measure ℝ) (f δ σ c : ℝ) : ℝ :=
  f / δ * ∫ φ in Ioi c, ((φ / c) ^ (σ - 1) - 1) ∂μ

/-- **Free entry removes factor rewards.** For `w ≠ 0`, the free-entry condition
`(1/δ) ∫_{(c,∞)} w f ((φ/c)^(σ−1) − 1) dμ = w f_e` holds exactly when `entryValue μ f δ σ c = f_e`.
Its economic use is a positive cost index `w` that scales both production and entry costs, as under
the source's equal factor intensity of entry and production.

Derived here.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), equations (11)–(13) and the
paragraph after (13) (free entry; with equal factor intensity of entry and production, (13) pins
the cutoff down independently of factor rewards). -/
theorem freeEntry_iff (μ : Measure ℝ) {w : ℝ} (hw : w ≠ 0) (f δ σ fe c : ℝ) :
    1 / δ * ∫ φ in Ioi c, w * f * ((φ / c) ^ (σ - 1) - 1) ∂μ = w * fe ↔
      entryValue μ f δ σ c = fe := by
  unfold entryValue
  rw [integral_const_mul]
  constructor
  · intro h
    have : w * (f / δ * ∫ φ in Ioi c, ((φ / c) ^ (σ - 1) - 1) ∂μ) = w * fe := by
      rw [← h]; ring
    exact mul_left_cancel₀ hw this
  · intro h
    rw [← h]; ring

/-- The positive part `max ((φ/c)^(σ−1) − 1) 0` of the entry integrand.

Derived here. -/
noncomputable def kern (σ c φ : ℝ) : ℝ := max ((φ / c) ^ (σ - 1) - 1) 0

/-- Above the cutoff the integrand is its own positive part.

Derived here. -/
theorem kern_eq {σ c φ : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hφ : c < φ) :
    kern σ c φ = (φ / c) ^ (σ - 1) - 1 := by
  unfold kern
  have h1 : 1 ≤ φ / c := by rw [le_div_iff₀ hc]; linarith
  have : 1 ≤ (φ / c) ^ (σ - 1) := one_le_rpow h1 (by linarith)
  exact max_eq_left (by linarith)

/-- Between `0` and the cutoff the positive part vanishes.

Derived here. -/
theorem kern_eq_zero {σ c φ : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hφ0 : 0 < φ) (hφ : φ ≤ c) :
    kern σ c φ = 0 := by
  unfold kern
  have h1 : φ / c ≤ 1 := by rw [div_le_one hc]; exact hφ
  have : (φ / c) ^ (σ - 1) ≤ 1 := rpow_le_one (div_nonneg hφ0.le hc.le) h1 (by linarith)
  exact max_eq_right (by linarith)

/-- The entry integral over `(c, ∞)` equals the integral of the positive part over `(0, ∞)`.

Derived here. -/
theorem integral_eq_kern (μ : Measure ℝ) {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    ∫ φ in Ioi c, ((φ / c) ^ (σ - 1) - 1) ∂μ = ∫ φ in Ioi 0, kern σ c φ ∂μ := by
  calc ∫ φ in Ioi c, ((φ / c) ^ (σ - 1) - 1) ∂μ = ∫ φ in Ioi c, kern σ c φ ∂μ :=
        setIntegral_congr_fun measurableSet_Ioi fun φ hφ => (kern_eq hσ hc hφ).symm
    _ = ∫ φ in Ioi 0, kern σ c φ ∂μ :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Ioi_subset_Ioi hc.le) fun φ hφ => kern_eq_zero hσ hc hφ.1 (not_lt.mp hφ.2)).symm

/-- The positive part is integrable on `(0, ∞)` when `φ^(σ−1)` is.

Derived here. -/
theorem kern_integrableOn (μ : Measure ℝ) {σ c : ℝ} (hc : 0 < c)
    (hint : IntegrableOn (fun φ => φ ^ (σ - 1)) (Ioi 0) μ) :
    IntegrableOn (kern σ c) (Ioi 0) μ := by
  have hmeas : Measurable (kern σ c) := by
    unfold kern
    exact ((measurable_id.div_const c).pow_const (σ - 1)).sub_const 1 |>.max measurable_const
  refine Integrable.mono' (hint.div_const (c ^ (σ - 1))) hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
  have hφ0 : 0 < φ := hφ
  unfold kern
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), ← div_rpow hφ0.le hc.le]
  have : 0 ≤ (φ / c) ^ (σ - 1) := rpow_nonneg (div_nonneg hφ0.le hc.le) _
  exact max_le (by linarith) this

/-- **The entry value is strictly decreasing.** For `0 < c₁ < c₂`, `f, δ > 0` and integrable
`φ^(σ−1)` on `(0, ∞)`, if the entry value at `c₂` is positive then it is strictly smaller than at
`c₁`.

Derived here: the positive part of the integrand decreases in the cutoff, strictly on `(c₁, ∞)`,
which has positive mass because the entry value at `c₂` is positive.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), equation (13) and Appendix A1 (the left
side of (13) is monotonically decreasing in the cutoff). -/
theorem entryValue_lt (μ : Measure ℝ) {f δ σ : ℝ} (hf : 0 < f) (hδ : 0 < δ) (hσ : 1 < σ)
    (hint : IntegrableOn (fun φ => φ ^ (σ - 1)) (Ioi 0) μ) {c₁ c₂ : ℝ} (h₁ : 0 < c₁)
    (h₁₂ : c₁ < c₂) (hpos : 0 < entryValue μ f δ σ c₂) :
    entryValue μ f δ σ c₂ < entryValue μ f δ σ c₁ := by
  have h₂ : 0 < c₂ := h₁.trans h₁₂
  have hs : 0 < σ - 1 := by linarith
  -- the entry value at `c₂` is positive, so `(c₂, ∞)` has positive mass
  have hmass : μ (Ioi c₂) ≠ 0 := by
    intro h0
    have : ∫ φ in Ioi c₂, ((φ / c₂) ^ (σ - 1) - 1) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    unfold entryValue at hpos
    rw [this, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  unfold entryValue
  rw [integral_eq_kern μ hσ h₂, integral_eq_kern μ hσ h₁]
  apply mul_lt_mul_of_pos_left _ (div_pos hf hδ)
  have i₁ := kern_integrableOn μ h₁ hint
  have i₂ := kern_integrableOn μ h₂ hint
  rw [← sub_pos, ← integral_sub i₁ i₂]
  have hnn : 0 ≤ᵐ[μ.restrict (Ioi 0)] fun φ => kern σ c₁ φ - kern σ c₂ φ := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
    have hφ0 : 0 < φ := hφ
    simp only [Pi.zero_apply, sub_nonneg]
    unfold kern
    refine max_le_max (sub_le_sub_right (rpow_le_rpow (div_nonneg hφ0.le h₂.le) ?_ hs.le) 1) le_rfl
    exact div_le_div_of_nonneg_left hφ0.le h₁ h₁₂.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn (i₁.sub i₂)]
  have hsub : Ioi c₁ ⊆ Function.support fun φ => kern σ c₁ φ - kern σ c₂ φ := by
    intro φ hφ
    have hφ1 : c₁ < φ := hφ
    have hφ0 : 0 < φ := h₁.trans hφ1
    rw [Function.mem_support, sub_ne_zero]
    apply ne_of_gt
    rw [kern_eq hσ h₁ hφ1]
    rcases le_or_gt φ c₂ with h | h
    · rw [kern_eq_zero hσ h₂ hφ0 h]
      have : 1 < φ / c₁ := by rw [lt_div_iff₀ h₁]; linarith
      linarith [one_lt_rpow this hs]
    · rw [kern_eq hσ h₂ h]
      have hlt : φ / c₂ < φ / c₁ := div_lt_div_of_pos_left hφ0 h₁ h₁₂
      linarith [rpow_lt_rpow (div_nonneg hφ0.le h₂.le) hlt hs]
  have hpos' : 0 < μ (Ioi c₁) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr hmass) (measure_mono (Ioi_subset_Ioi h₁₂.le))
  calc (0 : ENNReal) < μ (Ioi c₁) := hpos'
    _ = μ.restrict (Ioi 0) (Ioi c₁) := by
        rw [Measure.restrict_apply measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi h₁.le)]
    _ ≤ μ.restrict (Ioi 0) (Function.support fun φ => kern σ c₁ φ - kern σ c₂ φ) :=
        measure_mono hsub

/-- **The cutoff is unique.** For `f, δ, f_e > 0`, `σ > 1` and integrable `φ^(σ−1)` on `(0, ∞)`,
the free-entry equation `entryValue μ f δ σ c = f_e` has at most one solution `c > 0`. With the
model parameters and productivity law unchanged, an active industry under autarky and under
costless free trade solves this same equation, so the two cutoffs coincide whenever both exist.
This compares solutions of the common equation; it does not establish that either regime has an
equilibrium, and it is not an invariance to costly trade or to changed parameters.

Derived here, from `entryValue_lt`.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), equation (13) and the
paragraph after it, and Appendix A4 with Proposition 4(a) (the cutoff is unchanged from autarky to
costless free trade). -/
theorem cutoff_unique (μ : Measure ℝ) {f δ σ fe : ℝ} (hf : 0 < f) (hδ : 0 < δ) (hσ : 1 < σ)
    (hfe : 0 < fe) (hint : IntegrableOn (fun φ => φ ^ (σ - 1)) (Ioi 0) μ) {c₁ c₂ : ℝ}
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (e₁ : entryValue μ f δ σ c₁ = fe)
    (e₂ : entryValue μ f δ σ c₂ = fe) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with h | h | h
  · have := entryValue_lt μ hf hδ hσ hint h₁ h (by rw [e₂]; exact hfe)
    rw [e₁, e₂] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := entryValue_lt μ hf hδ hσ hint h₂ h (by rw [e₁]; exact hfe)
    rw [e₁, e₂] at this; exact absurd this (lt_irrefl _)

end Domains.Economics.Trade.BRSCutoff
