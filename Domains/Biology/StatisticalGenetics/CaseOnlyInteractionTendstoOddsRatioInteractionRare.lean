/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyInteraction
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rare-disease limit of the odds-ratio interaction

Assume `G` and `E` are independent, their probabilities `π_G` and `π_E` lie in `(0, 1)`, and
`ρ_{10}`, `ρ_{01}` and `ρ_{11}` are positive. Write the case and non-case cell masses as the
disease risk `ε ρ_{ij}` (with `ρ_{00} = 1`) and `1 - ε ρ_{ij}` times the population frequency of
the cell. This file proves `tendsto_oddsRatioInteraction_rare`: the odds-ratio interaction
tends to `ρ_{11} / (ρ_{10} ρ_{01})` as `ε → 0⁺`. The population frequencies cancel, leaving a
rational function of `ε` that is continuous at `0` with that value.

Sources: W. W. Piegorsch, C. R. Weinberg and J. A. Taylor, "Non-hierarchical logistic models
and case-only designs for assessing susceptibility in population-based case-control studies",
Stat. Med. 13 (1994) 153–162; T. J. VanderWeele et al., "Case-only gene-environment
interaction studies: when does association imply mechanistic interaction?", Genet. Epidemiol.
34 (2010) 327–334, Table 1, Background and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare
open WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted

open Filter Topology

/-- **Rare-disease limit** (VanderWeele et al. 2010). Let `G` and `E` be independent in the
population with `P(G = 1) = π_G ∈ (0, 1)` and `P(E = 1) = π_E ∈ (0, 1)`, and let the disease risk
in cell `(G, E) = (i, j)` be `ε ρ_{ij}` with `ρ_{00} = 1` and positive relative risks
`ρ_{10}, ρ_{01}, ρ_{11}`. Write the cell masses as risk times population frequency for cases and
`(1 - risk)` times frequency for non-cases. Then the odds-ratio interaction tends to
`ρ_{11} / (ρ_{10} ρ_{01})`, the risk-ratio interaction, as `ε → 0⁺`.

Source: VanderWeele et al. (2010), Background and Appendix A (the rare-disease approximation),
derived as a limit. -/
theorem tendsto_oddsRatioInteraction_rare {πG πE ρ10 ρ01 ρ11 : ℝ}
    (hG0 : 0 < πG) (hG1 : πG < 1) (hE0 : 0 < πE) (hE1 : πE < 1) (h10 : 0 < ρ10) (h01 : 0 < ρ01)
    (h11 : 0 < ρ11) :
    Tendsto (fun ε : ℝ => oddsRatioInteraction
        (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
        (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
        (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
        (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)))
      (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
  have hqG : 0 < 1 - πG := sub_pos.mpr hG1
  have hqE : 0 < 1 - πE := sub_pos.mpr hE1
  have hw00 : 0 < (1 - πG) * (1 - πE) := mul_pos hqG hqE
  have hw10 : 0 < πG * (1 - πE) := mul_pos hG0 hqE
  have hw01 : 0 < (1 - πG) * πE := mul_pos hqG hE0
  have hw11 : 0 < πG * πE := mul_pos hG0 hE0
  set F : ℝ → ℝ := fun ε => ρ11 * (1 - ε * ρ10) * (1 - ε * ρ01) /
      (ρ10 * ρ01 * ((1 - ε * ρ11) * (1 - ε))) with hF
  have hnum : ContinuousAt (fun ε : ℝ => ρ11 * (1 - ε * ρ10) * (1 - ε * ρ01)) 0 := by
    fun_prop
  have hden : ContinuousAt (fun ε : ℝ => ρ10 * ρ01 * ((1 - ε * ρ11) * (1 - ε))) 0 := by
    fun_prop
  have hden0 : (fun ε : ℝ => ρ10 * ρ01 * ((1 - ε * ρ11) * (1 - ε))) 0 ≠ 0 := by
    simp only [zero_mul, sub_zero, mul_one]
    exact mul_ne_zero h10.ne' h01.ne'
  have hFcont : ContinuousAt F 0 := hnum.div hden hden0
  have hF0 : F 0 = ρ11 / (ρ10 * ρ01) := by
    simp only [hF, zero_mul, sub_zero, mul_one]
  have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
    have h := hFcont.tendsto
    rw [hF0] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine Filter.Tendsto.congr' ?_ hlim
  have hε1 : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 := eventually_lt_nhds zero_lt_one
  have hε10 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * ρ10 < 1 := by
    have h : Tendsto (fun ε : ℝ => ε * ρ10) (𝓝 0) (𝓝 ((0:ℝ) * ρ10)) :=
      (by fun_prop : ContinuousAt (fun ε : ℝ => ε * ρ10) 0).tendsto
    rw [zero_mul] at h
    exact Filter.Tendsto.eventually_lt_const zero_lt_one h
  have hε01 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * ρ01 < 1 := by
    have h : Tendsto (fun ε : ℝ => ε * ρ01) (𝓝 0) (𝓝 ((0:ℝ) * ρ01)) :=
      (by fun_prop : ContinuousAt (fun ε : ℝ => ε * ρ01) 0).tendsto
    rw [zero_mul] at h
    exact Filter.Tendsto.eventually_lt_const zero_lt_one h
  have hε11 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * ρ11 < 1 := by
    have h : Tendsto (fun ε : ℝ => ε * ρ11) (𝓝 0) (𝓝 ((0:ℝ) * ρ11)) :=
      (by fun_prop : ContinuousAt (fun ε : ℝ => ε * ρ11) 0).tendsto
    rw [zero_mul] at h
    exact Filter.Tendsto.eventually_lt_const zero_lt_one h
  have hmem : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hmem, hε1.filter_mono nhdsWithin_le_nhds,
    hε10.filter_mono nhdsWithin_le_nhds, hε01.filter_mono nhdsWithin_le_nhds,
    hε11.filter_mono nhdsWithin_le_nhds] with ε hpos h1 h10' h01' h11'
  have hε : 0 < ε := hpos
  have h1ε : 0 < 1 - ε := sub_pos.mpr h1
  have h1ρ10 : 0 < 1 - ε * ρ10 := sub_pos.mpr h10'
  have h1ρ01 : 0 < 1 - ε * ρ01 := sub_pos.mpr h01'
  have h1ρ11 : 0 < 1 - ε * ρ11 := sub_pos.mpr h11'
  have ha : 0 < ε * ((1 - πG) * (1 - πE)) := mul_pos hε hw00
  have hb : 0 < (1 - ε) * ((1 - πG) * (1 - πE)) := mul_pos h1ε hw00
  have hc : 0 < ε * ρ10 * (πG * (1 - πE)) := mul_pos (mul_pos hε h10) hw10
  have hd : 0 < (1 - ε * ρ10) * (πG * (1 - πE)) := mul_pos h1ρ10 hw10
  have he : 0 < ε * ρ01 * ((1 - πG) * πE) := mul_pos (mul_pos hε h01) hw01
  have hf : 0 < (1 - ε * ρ01) * ((1 - πG) * πE) := mul_pos h1ρ01 hw01
  have hg : 0 < ε * ρ11 * (πG * πE) := mul_pos (mul_pos hε h11) hw11
  have hh : 0 < (1 - ε * ρ11) * (πG * πE) := mul_pos h1ρ11 hw11
  change F ε = oddsRatioInteraction _ _ _ _ _ _ _ _
  simp only [hF]
  unfold oddsRatioInteraction
  field_simp

end Domains.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare
