/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Basic.ENNReal.Inv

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

/-- Competitive inhibition has only a finite competitive inhibition constant. -/
def IsCompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic < ⊤ ∧ Kiu = ⊤

/-- Uncompetitive inhibition has only a finite uncompetitive inhibition constant. -/
def IsUncompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic = ⊤ ∧ Kiu < ⊤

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
public theorem_wanted linearMixedRate_spec (V Km : ℝ) (Kic Kiu : ℝ≥0∞)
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

end WantedExt.Biology.LinearMixedInhibitionWanted
