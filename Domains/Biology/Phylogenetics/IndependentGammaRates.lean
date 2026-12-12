/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Probability.Moments.Basic

/-!
# Independent gamma rates relaxed clock

Under the independent gamma rates (IGR) relaxed clock, each branch `e` has a positive duration
`Δ e`, the base rate `c` is positive, expected substitution lengths are `ℓ e = c * Δ e`, and the
variance-increase parameter `v > 0` (the source's σ²) sets the gamma law of each branch's effective
length `B e`: shape `ℓ e / v` at scale `v` (rate `1 / v`). This module proves
`independent_gamma_rates_laws` in `Domains.Biology.Phylogenetics.IndependentGammaRates`: each branch
has mean `ℓ e` and variance `v * ℓ e`, its average rate `c * B e ω / ℓ e` equals effective length
divided by duration, and, when the effective lengths are mutually independent, the total effective
length over any finite nonempty set of branches has the gamma law whose shape is the total expected
length divided by `v` at the same scale. The per-branch moments are transported from the gamma law
through `HasLaw`; the path law is identified through its moment generating function, from the MGF of
a sum of independent variables and uniqueness of the gamma MGF.

## References

* F. Ronquist et al., "A total-evidence approach to dating with fossils, applied to the early
  radiation of the Hymenoptera", Systematic Biology 61(6) (2012), 973–999, Materials and Methods,
  "Outline of Analyses" and "Relaxed-Clock Prior Parameters" (Figure 2),
  https://doi.org/10.1093/sysbio/sys058.
-/

namespace Domains.Biology.Phylogenetics.IndependentGammaRates

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The moment generating function of a gamma-distributed effective length is the MGF of its
gamma law. -/
private lemma mgf_eq_mgf_gammaMeasure {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ : E → ℝ} {B : E → Ω → ℝ} {v : ℝ}
    (hlaw : ∀ e, HasLaw (B e) (gammaMeasure (ℓ e / v) (1 / v)) P) (e : E) :
    mgf (B e) P = mgf id (gammaMeasure (ℓ e / v) (1 / v)) := by
  rw [← mgf_id_map (hlaw e).aemeasurable, (hlaw e).map_eq]

/-- The independent gamma rates (IGR) relaxed clock has positive branch durations `Δ e`,
base rate `c`, expected substitution lengths `ℓ e = c * Δ e`, and variance-increase
parameter `v > 0` (the source's σ²). Its effective lengths `B e` are mutually independent,
with gamma shape `ℓ e / v` and scale `v`. Mathlib uses shape and rate, hence the rate `1 / v`.
Each branch has mean `ℓ e` and variance `v * ℓ e`; its average rate
`c * B e ω / ℓ e` equals effective length divided by duration.

The total effective length of any finite nonempty path has gamma shape equal to its
total expected length divided by `v`, with the same scale `v`. Thus two independent
pieces sum to the undivided branch law, and all subdivisions with the same total
expected length give the same law. A path is represented by its finite set of distinct
branches; nonemptiness excludes the zero-length path, whose law is a point mass at zero.
`HasLaw` supplies almost-everywhere measurability of the effective lengths.

Source: F. Ronquist et al., "A total-evidence approach to dating with fossils, applied
to the early radiation of the Hymenoptera", Systematic Biology 61(6) (2012), 973–999,
Materials and Methods, "Outline of Analyses" and "Relaxed-Clock Prior Parameters"
(Figure 2), https://doi.org/10.1093/sysbio/sys058. -/
public theorem independent_gamma_rates_laws {E Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Δ ℓ : E → ℝ) (B : E → Ω → ℝ)
    (c v : ℝ) (hΔ : ∀ e, 0 < Δ e) (hc : 0 < c) (hℓ : ∀ e, ℓ e = c * Δ e)
    (hv : 0 < v) (hindep : iIndepFun B P)
    (hlaw : ∀ e, HasLaw (B e) (gammaMeasure (ℓ e / v) (1 / v)) P) :
    (∀ e, (∫ ω, B e ω ∂P) = ℓ e ∧ variance (B e) P = v * ℓ e ∧
      ∀ ω, c * B e ω / ℓ e = B e ω / Δ e) ∧
    (∀ s : Finset E, s.Nonempty →
      HasLaw (fun ω => ∑ e ∈ s, B e ω)
        (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) P) := by
  have hℓpos : ∀ e, 0 < ℓ e := fun e => by rw [hℓ e]; exact mul_pos hc (hΔ e)
  have hrate : 0 < 1 / v := by positivity
  have hv0 : v ≠ 0 := hv.ne'
  have hc0 : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_⟩
  · intro e
    have hshape : 0 < ℓ e / v := div_pos (hℓpos e) hv
    have hΔ0 : Δ e ≠ 0 := (hΔ e).ne'
    have hmean : (∫ ω, B e ω ∂P) = ℓ e := by
      have h := (hlaw e).integral_eq
      rw [integral_id_gammaMeasure hshape hrate] at h
      calc (∫ ω, B e ω ∂P) = (ℓ e / v) / (1 / v) := h
        _ = ℓ e := by field_simp
    have hvar : variance (B e) P = v * ℓ e := by
      have h := (hlaw e).variance_eq
      rw [variance_id_gammaMeasure hshape hrate] at h
      calc variance (B e) P = (ℓ e / v) / (1 / v) ^ 2 := h
        _ = v * ℓ e := by field_simp
    have hrate_eq : ∀ ω, c * B e ω / ℓ e = B e ω / Δ e := by
      intro ω
      rw [hℓ e]
      field_simp
    exact ⟨hmean, hvar, hrate_eq⟩
  · intro s hs
    have hℓs : 0 < ∑ e ∈ s, ℓ e := Finset.sum_pos (fun e _ => hℓpos e) hs
    have hshape_sum : 0 < (∑ e ∈ s, ℓ e) / v := div_pos hℓs hv
    have hmeas : ∀ e, AEMeasurable (B e) P := fun e => (hlaw e).aemeasurable
    have hS : AEMeasurable (∑ e ∈ s, B e) P :=
      Finset.aemeasurable_sum s (fun e _ => hmeas e)
    have hmgf : mgf id (P.map (∑ e ∈ s, B e))
        = mgf id (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) := by
      funext t
      by_cases ht : t < 1 / v
      · have hbase : 0 < (1 / v) / ((1 / v) - t) := div_pos hrate (by linarith)
        have hfactor : ∀ e : E, mgf (B e) P t = ((1 / v) / ((1 / v) - t)) ^ (ℓ e / v) :=
          fun e => by
            rw [mgf_eq_mgf_gammaMeasure hlaw e]
            exact mgf_gammaMeasure_of_lt (div_pos (hℓpos e) hv) hrate ht
        calc mgf id (P.map (∑ e ∈ s, B e)) t
            = ∏ e ∈ s, mgf (B e) P t := by
              rw [mgf_id_map hS]
              exact hindep.mgf_sum₀ hmeas s
          _ = ∏ e ∈ s, ((1 / v) / ((1 / v) - t)) ^ (ℓ e / v) :=
              Finset.prod_congr rfl (fun e _ => hfactor e)
          _ = ((1 / v) / ((1 / v) - t)) ^ ((∑ e ∈ s, ℓ e) / v) := by
              rw [← Real.rpow_sum_of_pos hbase, ← Finset.sum_div]
          _ = mgf id (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) t :=
              (mgf_gammaMeasure_of_lt hshape_sum hrate ht).symm
      · have ht' : 1 / v ≤ t := le_of_not_gt ht
        have hzero : ∀ e : E, mgf (B e) P t = 0 := fun e => by
          rw [mgf_eq_mgf_gammaMeasure hlaw e]
          exact mgf_undef
            (not_integrable_exp_mul_gammaMeasure (div_pos (hℓpos e) hv) hrate ht')
        have hLHS : mgf id (P.map (∑ e ∈ s, B e)) t = 0 := by
          rw [mgf_id_map hS, hindep.mgf_sum₀ hmeas s]
          obtain ⟨e, he⟩ := hs
          exact Finset.prod_eq_zero he (hzero e)
        have hRHS : mgf id (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) t = 0 :=
          mgf_undef (not_integrable_exp_mul_gammaMeasure hshape_sum hrate ht')
        rw [hLHS, hRHS]
    have hmap : P.map (∑ e ∈ s, B e) = gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v) :=
      eq_gammaMeasure_of_mgf_eq hshape_sum hrate hmgf
    have hfun : (fun ω => ∑ e ∈ s, B e ω) = ∑ e ∈ s, B e :=
      funext fun ω => (Finset.sum_apply ω s (fun e => B e)).symm
    rw [hfun]
    exact { aemeasurable := hS, map_eq := hmap }

end Domains.Biology.Phylogenetics.IndependentGammaRates
