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

The operational rate law of linear reversible inhibition: `linearMixedRate` is
`v(s,i) = V*s / (Km*(1+i/Kic) + s*(1+i/Kiu))` for limiting rate `V`, Michaelis constant `Km`,
competitive and uncompetitive inhibition constants `Kic, Kiu` in `(0,∞]`, and free substrate
and inhibitor concentrations `s, i ≥ 0`, with `i/∞ = 0`. `inhibitorRatio` and `inhibitorFactor`
are the quotient `i/K` and the factor `1+i/K`; `apparentV` and `apparentKm` are the apparent
constants `V/(1+i/Kiu)` and `Km*(1+i/Kic)/(1+i/Kiu)` at fixed `i`. The named cases on the
constants alone are `IsMixed` (both finite), its subdivisions `IsPredominantlyCompetitive`,
`IsPureNoncompetitive` and `IsPredominantlyUncompetitive`, and `HasNoInhibition` (both
infinite).

`linearMixedRate_spec` proves, for `V, Km > 0`, `Kic, Kiu > 0` and `s, i ≥ 0`, that the ratio
vanishes at `∞` and equals `i/K.toReal` at finite `K`; that the rate unfolds to its defining
quotient with a positive denominator; that the apparent constants are positive; that at fixed
`i` the rate is the Michaelis–Menten rate law `mmRate` in `s` with the apparent constants;
that the apparent efficiency is `(V/Km)/(1+i/Kic)`; that pure noncompetitive inhibition is
mixed; that mixed inhibition is exactly the three subdivisions; and that two infinite
constants give the uninhibited Michaelis–Menten rate. The proof establishes positivity of the
inhibitor factors from `ENNReal.toReal_nonneg` (which needs only `i ≥ 0`), clears denominators
for the two rational identities, and splits the mixed cases by trichotomy on the constants.

## References

* NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
  Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291,
  Sections 4.2, 6.2 and 6.4, Eqs. (21)–(22), https://iubmb.qmul.ac.uk/kinetics/ek4t6.html.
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

/-- The inhibitor factor is positive for nonnegative inhibitor concentrations. -/
private theorem inhibitorFactor_pos {K : ℝ≥0∞} {i : ℝ} (hi : 0 ≤ i) :
    0 < inhibitorFactor K i := by
  unfold inhibitorFactor inhibitorRatio
  have h : 0 ≤ (K⁻¹).toReal := ENNReal.toReal_nonneg
  have h2 := mul_nonneg hi h
  linarith

/-- The inhibitor ratio vanishes for an infinite inhibition constant. -/
private theorem inhibitorRatio_top (i : ℝ) : inhibitorRatio ⊤ i = 0 := by
  simp [inhibitorRatio]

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
    (HasNoInhibition Kic Kiu → linearMixedRate V Km Kic Kiu s i = mmRate V Km s) := by
  have hF1 : 0 < inhibitorFactor Kic i := inhibitorFactor_pos hi
  have hF2 : 0 < inhibitorFactor Kiu i := inhibitorFactor_pos hi
  have hD : 0 < Km * inhibitorFactor Kic i + s * inhibitorFactor Kiu i :=
    add_pos_of_pos_of_nonneg (mul_pos hKm hF1) (mul_nonneg hs hF2.le)
  have hAV : 0 < apparentV V Kiu i := by
    unfold apparentV
    exact div_pos hV hF2
  have hAKm : 0 < apparentKm Km Kic Kiu i := by
    unfold apparentKm
    exact div_pos (mul_pos hKm hF1) hF2
  refine ⟨inhibitorRatio_top i, ?_, rfl, hD, hAV, hAKm, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _
    simp only [inhibitorRatio, ENNReal.toReal_inv, div_eq_mul_inv]
  · have hF2' : inhibitorFactor Kiu i ≠ 0 := ne_of_gt hF2
    have hD' : Km * inhibitorFactor Kic i + s * inhibitorFactor Kiu i ≠ 0 := ne_of_gt hD
    have hAKmpos : 0 < Km * inhibitorFactor Kic i / inhibitorFactor Kiu i + s := by
      simpa [apparentKm] using add_pos_of_pos_of_nonneg hAKm hs
    have hAKms : Km * inhibitorFactor Kic i / inhibitorFactor Kiu i + s ≠ 0 :=
      ne_of_gt hAKmpos
    unfold linearMixedRate apparentV apparentKm mmRate
    field_simp
  · have hF1' : inhibitorFactor Kic i ≠ 0 := ne_of_gt hF1
    have hF2' : inhibitorFactor Kiu i ≠ 0 := ne_of_gt hF2
    have hKm' : Km ≠ 0 := ne_of_gt hKm
    unfold apparentV apparentKm
    field_simp
  · rintro ⟨rfl, hlt⟩
    exact ⟨hlt, hlt⟩
  · constructor
    · rintro ⟨hc, hu⟩
      rcases lt_trichotomy Kic Kiu with h | h | h
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (Or.inl ⟨h, hc⟩)
      · exact Or.inr (Or.inr ⟨h, hc⟩)
    · rintro (⟨hlt, hu⟩ | ⟨heq, hlt⟩ | ⟨hlt, hc⟩)
      · exact ⟨lt_trans hlt hu, hu⟩
      · subst heq
        exact ⟨hlt, hlt⟩
      · exact ⟨hc, lt_trans hlt hc⟩
  · rintro ⟨rfl, rfl⟩
    simp only [linearMixedRate, mmRate, inhibitorFactor, inhibitorRatio_top, add_zero,
      mul_one]

end WantedExt.Biology.LinearMixedInhibitionWanted
