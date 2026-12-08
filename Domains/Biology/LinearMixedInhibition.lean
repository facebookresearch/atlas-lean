/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Basic.ENNReal.Inv

/-!
# Linear mixed-inhibition rate law

For a limiting rate `V > 0`, a Michaelis constant `Km > 0` and operational inhibition
constants `Kic, Kiu ∈ (0, ∞]`, the linear mixed-inhibition rate law is the steady-state
initial rate `v(s, i) = V*s / (Km*(1 + i/Kic) + s*(1 + i/Kiu))` in the free substrate
`s ≥ 0` and free inhibitor `i ≥ 0` concentrations, with the convention `i/∞ = 0`. At each
fixed `i` it is the Michaelis–Menten rate law in `s` with apparent constants
`V/(1 + i/Kiu)` and `Km*(1 + i/Kic)/(1 + i/Kiu)`; their ratio is `(V/Km)/(1 + i/Kic)`.

This file defines the inhibitor ratio `i/K` (`inhibitorRatio`), the linear inhibitor
factor `1 + i/K` (`inhibitorFactor`), the rate law (`linearMixedRate`), the apparent
constants (`apparentV`, `apparentKm`) and the named cases (`IsMixed`,
`IsPureNoncompetitive`, `IsPredominantlyCompetitive`, `IsPredominantlyUncompetitive`,
`HasNoInhibition`).

## Main results

* `linearMixedRate_spec`: the defining equation of `linearMixedRate`, positivity of its
  denominator and of the apparent constants, the reduction to `mmRate` with the apparent
  constants, the ratio of the apparent constants, the inclusion of pure noncompetitive
  inhibition in mixed inhibition, the subdivision of mixed inhibition into predominantly
  competitive, pure noncompetitive and predominantly uncompetitive cases, and the
  no-inhibition case.

## References

* NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
  Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291,
  Sections 4.2, 6.2 and 6.4, Eqs. (21)–(22), https://iubmb.qmul.ac.uk/kinetics/ek4t6.html;
* A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and
  mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition and
  Medicinal Chemistry 38(1) (2023), 2245168, Introduction and Results, Case I,
  https://doi.org/10.1080/14756366.2023.2245168.
-/

@[expose] public section

namespace WantedExt.Biology.LinearMixedInhibitionWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten
open scoped ENNReal

/-- The quotient `i/K` for an inhibition constant, with `i/∞ = 0`. -/
noncomputable def inhibitorRatio (K : ℝ≥0∞) (i : ℝ) : ℝ :=
  i * (K⁻¹).toReal

/-- The linear inhibitor factor `1 + i/K`. -/
noncomputable def inhibitorFactor (K : ℝ≥0∞) (i : ℝ) : ℝ :=
  1 + inhibitorRatio K i

/-- The steady-state initial rate `V*s / (Km*(1 + i/Kic) + s*(1 + i/Kiu))` in free substrate `s`
and free inhibitor `i`, with `i/∞ = 0`. -/
noncomputable def linearMixedRate (V Km : ℝ) (Kic Kiu : ℝ≥0∞) (s i : ℝ) : ℝ :=
  V * s / (Km * inhibitorFactor Kic i + s * inhibitorFactor Kiu i)

/-- The apparent limiting rate `V/(1 + i/Kiu)` at free inhibitor concentration `i`. -/
noncomputable def apparentV (V : ℝ) (Kiu : ℝ≥0∞) (i : ℝ) : ℝ :=
  V / inhibitorFactor Kiu i

/-- The apparent Michaelis constant `Km*(1 + i/Kic)/(1 + i/Kiu)` at free inhibitor
concentration `i`. -/
noncomputable def apparentKm (Km : ℝ) (Kic Kiu : ℝ≥0∞) (i : ℝ) : ℝ :=
  Km * inhibitorFactor Kic i / inhibitorFactor Kiu i

/-- Mixed inhibition has two finite inhibition constants. -/
def IsMixed (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic < ⊤ ∧ Kiu < ⊤

/-- Pure noncompetitive inhibition has equal finite inhibition constants. -/
def IsPureNoncompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic = Kiu ∧ Kic < ⊤

/-- Predominantly competitive mixed inhibition has `Kic < Kiu < ∞`. -/
def IsPredominantlyCompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic < Kiu ∧ Kiu < ⊤

/-- Predominantly uncompetitive mixed inhibition has `Kiu < Kic < ∞`. -/
def IsPredominantlyUncompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kiu < Kic ∧ Kic < ⊤

/-- Both inhibition constants are infinite. -/
def HasNoInhibition (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic = ⊤ ∧ Kiu = ⊤

/-- The inhibitor ratio at any `K` equals `i / K.toReal`. -/
private theorem inhibitorRatio_eq_div {K : ℝ≥0∞} {i : ℝ} :
    inhibitorRatio K i = i / K.toReal := by
  simp only [inhibitorRatio, ENNReal.toReal_inv, div_eq_mul_inv]

/-- The inhibitor factor is at least `1` for nonnegative `i`, at any `K`. -/
private theorem one_le_inhibitorFactor {K : ℝ≥0∞} {i : ℝ} (hi : 0 ≤ i) :
    1 ≤ inhibitorFactor K i := by
  have h : (0 : ℝ) ≤ i * (K⁻¹).toReal := mul_nonneg hi ENNReal.toReal_nonneg
  simpa only [inhibitorFactor, inhibitorRatio] using le_add_of_nonneg_right h

/-- The inhibitor factor at `K = ∞` equals `1`. -/
private theorem inhibitorFactor_top (i : ℝ) : inhibitorFactor ⊤ i = 1 := by
  simp only [inhibitorFactor, inhibitorRatio, ENNReal.inv_top, ENNReal.toReal_zero,
    mul_zero, add_zero]

/-- **Linear mixed-inhibition rate law.** For `V, Km > 0`, positive possibly infinite
operational inhibition constants `Kic, Kiu`, and nonnegative free concentrations `s, i`,
`linearMixedRate` is `V*s / (Km*(1+i/Kic) + s*(1+i/Kiu))`, with `i/∞ = 0`.
At each fixed `i` it is the existing Michaelis–Menten rate law with apparent constants
`V/(1+i/Kiu)` and `Km*(1+i/Kic)/(1+i/Kiu)`; their ratio is `(V/Km)/(1+i/Kic)`.
The denominator and apparent constants are positive, including at `s = 0`.

The named cases depend on the constants alone. Pure noncompetitive inhibition is also
mixed; the mixed subdivisions compare `Kic` and `Kiu`. Two infinite constants give
no inhibition. The constants are operational, without a molecular dissociation model.
The rate is a steady-state initial rate in free concentrations, and “linear” refers to
the denominator's inhibitor factors.

Sources: NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291,
Sections 4.2, 6.2 and 6.4, Eqs. (21)–(22), https://iubmb.qmul.ac.uk/kinetics/ek4t6.html;
A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and
mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition and
Medicinal Chemistry 38(1) (2023), 2245168, Introduction and Results, Case I,
https://doi.org/10.1080/14756366.2023.2245168. -/
public theorem linearMixedRate_spec (V Km : ℝ) (Kic Kiu : ℝ≥0∞)
    (hV : 0 < V) (hKm : 0 < Km) (hKic : 0 < Kic) (hKiu : 0 < Kiu)
    (s i : ℝ) (hs : 0 ≤ s) (hi : 0 ≤ i) :
    inhibitorRatio ⊤ i = 0 ∧
    (∀ (K : ℝ≥0∞), 0 < K → K < ⊤ → inhibitorRatio K i = i / K.toReal) ∧
    linearMixedRate V Km Kic Kiu s i =
      V * s / (Km * (1 + inhibitorRatio Kic i) + s * (1 + inhibitorRatio Kiu i)) ∧
    0 < Km * inhibitorFactor Kic i + s * inhibitorFactor Kiu i ∧
    0 < apparentV V Kiu i ∧
    0 < apparentKm Km Kic Kiu i ∧
    linearMixedRate V Km Kic Kiu s i =
      mmRate (apparentV V Kiu i) (apparentKm Km Kic Kiu i) s ∧
    apparentV V Kiu i / apparentKm Km Kic Kiu i =
      (V / Km) / inhibitorFactor Kic i ∧
    (IsPureNoncompetitive Kic Kiu → IsMixed Kic Kiu) ∧
    (IsMixed Kic Kiu ↔ IsPredominantlyCompetitive Kic Kiu ∨
      IsPureNoncompetitive Kic Kiu ∨ IsPredominantlyUncompetitive Kic Kiu) ∧
    (HasNoInhibition Kic Kiu → linearMixedRate V Km Kic Kiu s i = mmRate V Km s)
    := by
  -- The frozen statement keeps the positive inhibition constants `hKic` and `hKiu`,
  -- but the proof does not use them: `1 ≤ inhibitorFactor K i` holds for every `K`
  -- when `0 ≤ i`. The other hypotheses (`hV`, `hKm`, `hs`, `hi`) are all used.
  have _ := hKic
  have _ := hKiu
  have hFc1 : 1 ≤ inhibitorFactor Kic i := one_le_inhibitorFactor hi
  have hFu1 : 1 ≤ inhibitorFactor Kiu i := one_le_inhibitorFactor hi
  have hFc : 0 < inhibitorFactor Kic i := lt_of_lt_of_le one_pos hFc1
  have hFu : 0 < inhibitorFactor Kiu i := lt_of_lt_of_le one_pos hFu1
  have hD : 0 < Km * inhibitorFactor Kic i + s * inhibitorFactor Kiu i :=
    add_pos_of_pos_of_nonneg (mul_pos hKm hFc) (mul_nonneg hs hFu.le)
  have hR : 0 < Km * inhibitorFactor Kic i / inhibitorFactor Kiu i + s :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos hKm hFc) hFu) hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inhibitorRatio, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero]
  · intro K _ _
    exact inhibitorRatio_eq_div
  · simp only [linearMixedRate, inhibitorFactor]
  · exact hD
  · exact div_pos hV hFu
  · exact div_pos (mul_pos hKm hFc) hFu
  · simp only [linearMixedRate, apparentV, apparentKm, mmRate]
    field_simp [hD.ne', hFu.ne', hR.ne']
  · simp only [apparentV, apparentKm]
    field_simp [hKm.ne', hFc.ne', hFu.ne', (div_pos (mul_pos hKm hFc) hFu).ne']
  · intro h
    obtain ⟨heq, hlt⟩ := h
    subst heq
    exact ⟨hlt, hlt⟩
  · constructor
    · intro h
      obtain ⟨hlt_c, hlt_u⟩ := h
      rcases lt_trichotomy Kic Kiu with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hlt_u⟩
      · exact Or.inr (Or.inl ⟨heq, hlt_c⟩)
      · exact Or.inr (Or.inr ⟨hgt, hlt_c⟩)
    · intro h
      rcases h with ⟨hlt, hlt_u⟩ | ⟨heq, hlt_c⟩ | ⟨hgt, hlt_c⟩
      · exact ⟨lt_trans hlt hlt_u, hlt_u⟩
      · subst heq
        exact ⟨hlt_c, hlt_c⟩
      · exact ⟨hlt_c, lt_trans hgt hlt_c⟩
  · intro h
    obtain ⟨hc, hu⟩ := h
    simp only [linearMixedRate, mmRate, hc, hu, inhibitorFactor_top, mul_one]

end WantedExt.Biology.LinearMixedInhibitionWanted
