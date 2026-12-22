/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.LinearMixedInhibitionWanted

@[expose] public section

namespace WantedExt.Biology.DoubleReciprocalMixedInhibitionWanted

open WantedExt.Biology.LinearMixedInhibitionWanted
open scoped ENNReal

/-- The intercept replot `A(i) = (1 + i/Kiu) / V`: the `1/v` intercept of the double-reciprocal
line at free inhibitor concentration `i`, with `i/∞ = 0`. -/
noncomputable def interceptReplot (V : ℝ) (Kiu : ℝ≥0∞) (i : ℝ) : ℝ :=
  inhibitorFactor Kiu i / V

/-- The slope replot `B(i) = (Km / V) * (1 + i/Kic)`: the slope of the double-reciprocal line at
free inhibitor concentration `i`, with `i/∞ = 0`. -/
noncomputable def slopeReplot (V Km : ℝ) (Kic : ℝ≥0∞) (i : ℝ) : ℝ :=
  Km / V * inhibitorFactor Kic i

/-- The abscissa `x* = -Kic / (Km * Kiu)` of the common point of the double-reciprocal lines when
both inhibition constants are finite. -/
noncomputable def commonAbscissa (Km : ℝ) (Kic Kiu : ℝ≥0∞) : ℝ :=
  -(Kic.toReal / (Km * Kiu.toReal))

/-- The ordinate `y* = (1 - Kic / Kiu) / V` of the common point of the double-reciprocal lines
when both inhibition constants are finite. -/
noncomputable def commonOrdinate (V : ℝ) (Kic Kiu : ℝ≥0∞) : ℝ :=
  (1 - Kic.toReal / Kiu.toReal) / V

/-- **Double-reciprocal lines under linear mixed inhibition.** Let `V, Km > 0` and
`0 < Kic, Kiu ≤ ∞`, and for each free inhibitor concentration `i` let `L_i` be the line
`y = A(i) + B(i) x` in the plane with `x = 1/s` and `y = 1/v`, where `A(i) = (1 + i/Kiu)/V` and
`B(i) = (Km/V)(1 + i/Kic)`, with `i/∞ = 0`. Then:

1. for all `s > 0` and `i ≥ 0` the rate `v(s, i)` of the linear mixed-inhibition law is positive
   and `(1/s, 1/v(s, i))` lies on `L_i`;
2. `A` and `B` are affine in `i`; if `Kic < ∞`, `B(i) = 0` exactly when `i = -Kic`; if
   `Kiu < ∞`, `A(i) = 0` exactly when `i = -Kiu`; `B` is the constant `Km/V` if `Kic = ∞`, and
   `A` the constant `1/V` if `Kiu = ∞`;
3. for `i₁ ≠ i₂` with `i₁, i₂ ≥ 0`: in the competitive case (`Kic < ∞ = Kiu`) the lines `L_{i₁}`
   and `L_{i₂}` meet exactly at `(0, 1/V)`; in the uncompetitive case (`Kic = ∞ > Kiu`) both have
   slope `Km/V`, have different intercepts and do not meet; with both constants finite they meet
   exactly at `(x*, y*)`, with `x* = -Kic/(Km Kiu)` and `y* = (1 - Kic/Kiu)/V`;
4. with both constants finite, `x* < 0`; `y* = 0`, `y* > 0` or `y* < 0` according as
   `Kic = Kiu`, `Kic < Kiu` or `Kic > Kiu`; and `x* = -1/Km` if `Kic = Kiu`.

Sources: NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291, Section 6.4,
Eqs. (21)–(22) and the determination of `Kic` and `Kiu` from slopes and intercepts of plots of
`1/v` against `1/[A]`, https://iubmb.qmul.ac.uk/kinetics/ek4t6.html; A. Pesaresi, "Mixed and
non-competitive enzyme inhibition: underlying mechanisms and mechanistic irrelevance of the
formal two-site model", Journal of Enzyme Inhibition and Medicinal Chemistry 38(1) (2023),
2245168, Figure 1B legend, https://doi.org/10.1080/14756366.2023.2245168. -/
public theorem_wanted doubleReciprocal_lines_spec (V Km : ℝ) (Kic Kiu : ℝ≥0∞)
    (hV : 0 < V) (hKm : 0 < Km) (hKic : 0 < Kic) (hKiu : 0 < Kiu) :
    (∀ s i : ℝ, 0 < s → 0 ≤ i →
      0 < linearMixedRate V Km Kic Kiu s i ∧
      1 / linearMixedRate V Km Kic Kiu s i =
        interceptReplot V Kiu i + slopeReplot V Km Kic i * (1 / s)) ∧
    (∃ a b : ℝ, ∀ i, interceptReplot V Kiu i = a + b * i) ∧
    (∃ a b : ℝ, ∀ i, slopeReplot V Km Kic i = a + b * i) ∧
    (Kic < ⊤ → ∀ i, slopeReplot V Km Kic i = 0 ↔ i = -Kic.toReal) ∧
    (Kiu < ⊤ → ∀ i, interceptReplot V Kiu i = 0 ↔ i = -Kiu.toReal) ∧
    (Kic = ⊤ → ∀ i, slopeReplot V Km Kic i = Km / V) ∧
    (Kiu = ⊤ → ∀ i, interceptReplot V Kiu i = 1 / V) ∧
    (∀ i₁ i₂ : ℝ, 0 ≤ i₁ → 0 ≤ i₂ → i₁ ≠ i₂ →
      (IsCompetitive Kic Kiu → ∀ x y : ℝ,
        (y = interceptReplot V Kiu i₁ + slopeReplot V Km Kic i₁ * x ∧
          y = interceptReplot V Kiu i₂ + slopeReplot V Km Kic i₂ * x) ↔
        (x = 0 ∧ y = 1 / V)) ∧
      (IsUncompetitive Kic Kiu →
        slopeReplot V Km Kic i₁ = Km / V ∧ slopeReplot V Km Kic i₂ = Km / V ∧
        interceptReplot V Kiu i₁ ≠ interceptReplot V Kiu i₂ ∧
        ∀ x : ℝ, interceptReplot V Kiu i₁ + slopeReplot V Km Kic i₁ * x ≠
          interceptReplot V Kiu i₂ + slopeReplot V Km Kic i₂ * x) ∧
      (IsMixed Kic Kiu → ∀ x y : ℝ,
        (y = interceptReplot V Kiu i₁ + slopeReplot V Km Kic i₁ * x ∧
          y = interceptReplot V Kiu i₂ + slopeReplot V Km Kic i₂ * x) ↔
        (x = commonAbscissa Km Kic Kiu ∧ y = commonOrdinate V Kic Kiu))) ∧
    (IsMixed Kic Kiu →
      commonAbscissa Km Kic Kiu < 0 ∧
      (commonOrdinate V Kic Kiu = 0 ↔ Kic = Kiu) ∧
      (0 < commonOrdinate V Kic Kiu ↔ Kic < Kiu) ∧
      (commonOrdinate V Kic Kiu < 0 ↔ Kiu < Kic) ∧
      (Kic = Kiu → commonAbscissa Km Kic Kiu = -(1 / Km)))

end WantedExt.Biology.DoubleReciprocalMixedInhibitionWanted
