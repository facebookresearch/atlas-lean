/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Analysis.ODE.LyapunovIntegral
public import Domains.Biology.Epidemiology.SEIRGlobalStability
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.Transform
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global stability of SIR and SEIR models with concave nonlinear incidence

Korobeinikov and Maini (2005, Section 4) consider the normalized SIR and SEIR models with
incidence `h(S) g(I)`, birth and death rate `μ > 0`, recovery rate `δ ≥ 0` and latency rate
`θ > 0`:

  SIR (4.1):  `S' = μ - h(S) g(I) - μ S`,  `I' = h(S) g(I) - (δ + μ) I`;
  SEIR (4.2): `S' = μ - h(S) g(I) - μ S`,  `E' = h(S) g(I) - (θ + μ) E`,
              `I' = θ E - (δ + μ) I`

(`sirField`, `seirField`), under the adapted incidence hypotheses `Incidence`, with basic
reproduction numbers `R₀ = h(1) g'(0) / (B (δ + μ))`, `B = 1` for SIR and `B = (θ + μ) / θ` for
SEIR (`sirR0`, `seirR0`, `slopeAtZero`), and global stability of an equilibrium within the closed
nonnegative orthant (`GloballyStable`). Proved here, under these hypotheses, is the source's Theorem
4.1 for the SIR model. If `R₀ ≤ 1`, the disease-free equilibrium `(1, 0)` is the only equilibrium in
the closed nonnegative quadrant, and it is Lyapunov stable for and attracts every solution in that
quadrant (`sir_diseaseFree_globallyStable`). If `R₀ > 1`, there is exactly one equilibrium with
`I > 0` in the quadrant, both its coordinates are positive, and it is Lyapunov stable for the
solutions in the closed quadrant and attracts every such solution with `I(0) > 0`
(`sir_endemic_globallyStable`). Also proved is Theorem 4.1 for the SEIR model. If `R₀ ≤ 1`, the
disease-free equilibrium `(1, 0, 0)` is the only equilibrium in the closed nonnegative orthant, and
it is Lyapunov stable for and attracts every solution in that orthant
(`seir_diseaseFree_globallyStable`). If `R₀ > 1`, there is exactly one equilibrium with `I > 0` in
the orthant, all its coordinates are positive, and it is Lyapunov stable for the solutions in the
closed orthant and attracts every such solution with `E(0) + I(0) > 0`
(`seir_endemic_globallyStable`).

`Incidence` adapts the source's conditions (2.1)–(2.3), which ask that the incidence
`f(S, I) = h(S) g(I)` vanish when `S = 0` or `I = 0`, have positive partial derivatives for
`S, I > 0` and satisfy `∂²f/∂I² ≤ 0`; the source's proofs also take `h` and `g` increasing.
Neither set of conditions implies the other. The adaptation relaxes the interior conditions, since
a strictly increasing `C¹` function `h` may have a zero derivative at an interior point and
concavity of `g` needs no second derivative. It adds regularity at the boundary: `h` and `g` are
`C¹` up to `0`, so the right slope `g'(0)` in `R₀` is a real number, whereas (2.1)–(2.3) allow
`g(I) = √I`, whose slope at `0` is infinite (the source keeps a finite slope at `0` as the
separate assumption (2.4)). The adaptation still gives what the proof of Theorem 4.1 uses: `h`
and `g` are positive on `(0, ∞)`, so the Lyapunov functions are defined; `h(S) - h(S*)` has the
sign of `S - S*`; `g(I) / I` is nonincreasing on `(0, ∞)`, which gives (4.5) and
`g(I) ≤ g'(0) I`; the partial derivatives `∂V/∂S = 1 - h(S*) / h(S)` and
`∂V/∂I = B (1 - g(I*) / g(I))` of the Lyapunov function (4.4) increase strictly, so `Q*` is its
only extremum; and the equilibrium equations (4.3) have exactly one solution with `S* ≥ 0` and
`I* > 0` when `R₀ > 1` and none when `R₀ ≤ 1`. All of these are proved, here and in
`MathlibExt.Analysis.ODE.LyapunovIntegral`: `h` and `g` are positive on `(0, ∞)`
(`Incidence.h_pos`, `Incidence.g_pos`); `g(I) / I` is nonincreasing (`Incidence.g_mul_le_g_mul`),
which gives (4.5), and with it the sign of the term of the Lyapunov derivative that (4.5) controls
(`Incidence.g_cross_nonneg`), and `g(I) ≤ g'(0) I` (`Incidence.g_le_slopeAtZero_mul`); the integral
terms of (4.4) decrease strictly below their base point and increase strictly above it
(`lyapunovIntegral_strictAntiOn`, `lyapunovIntegral_strictMonoOn`); and, for the SIR model, (4.3)
has no solution with `S* ≥ 0` and `I* > 0` when `R₀ ≤ 1` (`sir_eq_of_field_eq_zero`) and exactly
one when `R₀ > 1` (`sir_exists_endemic`), and for the SEIR model, none when `R₀ ≤ 1`
(`seir_eq_of_field_eq_zero`) and exactly one when `R₀ > 1` (`seir_exists_endemic`). The sign of
`h(S) - h(S*)` is the strict monotonicity of `h` itself.

The incidence functions are only constrained on `[0, ∞)`, so the models are considered on the
closed nonnegative orthant, and `GloballyStable` quantifies over the solutions that stay in a
given state space `D`. The closed orthant is forward invariant for the solutions of every locally
Lipschitz extension of either vector field, a standard fact not proved here, so for such an
extension this restriction leaves out no solution that starts in the orthant.

## Main definitions

* `Incidence`: the adapted incidence hypotheses on `h` and `g`.
* `slopeAtZero`: the right slope `g'(0)`.
* `sirField`, `seirField`: the vector fields of the two models.
* `sirR0`, `seirR0`: their basic reproduction numbers.
* `GloballyStable`: Lyapunov stability for, and attraction of, the solutions in a state space.

## Main results

* `sir_diseaseFree_globallyStable`: **Korobeinikov–Maini theorem, disease-free case, SIR**.
* `sir_endemic_globallyStable`: **Korobeinikov–Maini theorem, endemic case, SIR**.
* `seir_diseaseFree_globallyStable`: **Korobeinikov–Maini theorem, disease-free case, SEIR**.
* `seir_endemic_globallyStable`: **Korobeinikov–Maini theorem, endemic case, SEIR**.

## Implementation notes

Write `Φ(S) = ∫₁ˢ (1 - h(1) / h(σ)) dσ` for `S > 0`, the Lyapunov integral
`MathlibExt.Analysis.ODE.LyapunovIntegral.lyapunovIntegral h 1`: it vanishes at `1`, decreases
strictly on `(0, 1]` and increases strictly on `[1, ∞)`, since its derivative `1 - h(1) / h(S)` has
the sign of `S - 1` (`hasDerivAt_lyapunovIntegral`, `lyapunovIntegral_strictAntiOn`,
`lyapunovIntegral_strictMonoOn`). For `h = id` it is main's Volterra function `SEIRVital.volterra`
(`lyapunovIntegral_id_eq_volterra`). Up to a constant, `V(S, I) = Φ(S) + I` is the Lyapunov
function `U` of the source. Along the field, at `S > 0` and
`I ≥ 0`, its derivative is `μ (1 - S) (1 - h(1) / h(S)) + h(1) g(I) - (δ + μ) I`, and concavity
gives `g(I) ≤ g'(0) I` (`Incidence.g_le_slopeAtZero_mul`, from Mathlib's
`ConcaveOn.slope_le_derivWithin`), so `R₀ ≤ 1` bounds it by
`-μ (S - 1) (1 - h(1) / h(S)) ≤ 0` (`sir_lyapunov_deriv_le`).

Along a solution in the closed quadrant the susceptible fraction is positive at every time `t > 0`,
since `S' = μ > 0` wherever `S = 0` (`sir_fst_pos`, from
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt`). So `V` is defined and
nonincreasing from any time `t₀ > 0` on, and from `t₀ = 0` when `S(0) > 0`
(`sir_lyapunov_antitoneOn`). Lyapunov stability follows from the behaviour of `Φ` near `1`
(`sir_lyapunovStable`). For attraction, with `S(0) > 0`, the solution is bounded and `S'` with it,
and `V` decreases at least at the rate `μ (S - 1) (1 - h(1) / h(S))`, so
`MathlibExt.Analysis.ODE.LyapunovIntegral.tendsto_of_dissipation` gives `S → 1` and the convergence
of `V` to some `L ≥ 0`; then `I → L`, and `L > 0` would make `S'` tend to `-h(1) g(L) < 0`, so
`L = 0` (`sir_tendsto_of_fst_pos`, following `Domains.Biology.Ecology.RosenzweigMacArthur`). Any
other solution is treated from time `1` on, where `S > 0`, through Mathlib's
`IsIntegralCurveOn.comp_add` and `Filter.map_add_atTop_eq` (`sir_tendsto`). The equilibrium is
unique because at an equilibrium with `I > 0`, `S < 1` and
`(δ + μ) I = h(S) g(I) < h(1) g'(0) I ≤ (δ + μ) I` (`sir_eq_of_field_eq_zero`).

For the endemic case, an equilibrium with `S ≥ 0` and `I > 0` has `S = 1 - c I` with
`c = (δ + μ) / μ` and `h(1 - c I) g(I) / I = δ + μ`. The left side decreases strictly in
`I ∈ (0, 1 / c]`, since `h(1 - c I)` does and `g(I) / I` does not increase; it tends to
`h(1) g'(0) > δ + μ` as `I → 0` and vanishes at `1 / c`, so the intermediate value theorem gives
exactly one solution (`sir_exists_endemic`). At this equilibrium `(S*, I*)`, the Lyapunov function
is `V(S, I) = ∫_{S*}^S (1 - h(S*) / h(σ)) dσ + ∫_{I*}^I (1 - g(I*) / g(σ)) dσ`, up to a constant the
source's (4.4) with `C = 0` and `B = 1`. Along the field, at `S, I > 0`, its derivative is
`-μ (S - S*) (1 - h(S*) / h(S))` plus `-h(S*) g(I*)` times
`(h(S) - h(S*))² / (h(S) h(S*)) + (g(I*) - g(I)) (g(I) I* - g(I*) I) / (g(I) g(I*) I*)`, the
source's formula, with `(δ + μ) I* = h(S*) g(I*)`; the last term is nonnegative by (4.5)
(`sir_endemic_lyapunov_deriv_le`). Along a solution in the closed quadrant, `I(0) > 0` keeps `I`
positive (`sir_snd_pos`), and `S + I` stays bounded (`sir_fst_add_snd_le`). Lyapunov stability
follows from the behaviour of both integral terms near `(S*, I*)` (`sir_endemic_lyapunovStable`).
For attraction with `S(0), I(0) > 0`, the dissipation gives `S → S*` and `V → L ≥ 0` as before, so
the integral term in `I` tends to `L`. If `L > 0`, then `I` eventually stays at distance at least
some `η > 0` from `I*`, on one side of it since `I` is continuous, and `S' - h(S*) (g(I*) - g(I))`
tends to `0`, so `S'` would eventually keep one sign, at least a positive constant in absolute
value, against `S` staying positive and bounded. So `L = 0` and `I → I*`
(`sir_endemic_tendsto_of_pos`). Any other solution with `I(0) > 0` is treated from time `1` on
(`sir_endemic_tendsto`).

For the disease-free case of the SEIR model, with `B = (θ + μ) / θ`, the Lyapunov function
`V(S, E, I) = Φ(S) + E + B I` is, up to a constant, the source's `U` (proof of Theorem 4.1(ii),
p. 125). Along the field, at `S > 0` and `I ≥ 0`, its derivative is
`μ (1 - S) (1 - h(1) / h(S)) + h(1) g(I) - B (δ + μ) I`, since
`B θ = θ + μ`, so `R₀ ≤ 1` bounds it by `-μ (S - 1) (1 - h(1) / h(S))` (`seir_lyapunov_deriv_le`).
Along a solution in the closed orthant, the susceptible fraction is positive at every time `t > 0`
(`seir_fst_pos`), it stays below `1 + max (S(0) - 1) 0` (`susceptible_le`), and `S'` is bounded with
it (`abs_susceptible_deriv_le`). Lyapunov stability follows from the behaviour of `Φ` near `1`
(`seir_lyapunovStable`). For attraction with `S(0) > 0`, the dissipation gives `S → 1` and
`V → L ≥ 0`, so `Q = E + B I` tends to `L`. If `L > 0`, then `I' = θ Q - (θ + δ + 2 μ) I` is
eventually at least `θ L / 4` wherever `I ≤ θ L / (4 (θ + δ + 2 μ))`, so `I` eventually stays above
that level, and `S'` would eventually stay below `-h(1) g(θ L / (4 (θ + δ + 2 μ))) / 2`, against
`S > 0`. So `L = 0`, and `E, I → 0` (`seir_tendsto_of_fst_pos`). Any other solution is treated from
time `1` on (`seir_tendsto`). The equilibrium is unique as for the SIR model, since at an
equilibrium with `I > 0`, `S < 1` and `h(S) g(I) = B (δ + μ) I` (`seir_eq_of_field_eq_zero`).

For the endemic case of the SEIR model, an equilibrium with `S, E ≥ 0` and `I > 0` has
`E = (δ + μ) I / θ`, and `(S, I)` is then an equilibrium of the SIR field with `δ + μ` replaced by
`B (δ + μ)`, which has the same reproduction number, so `sir_exists_endemic` gives exactly one
(`seir_exists_endemic`). At this equilibrium `(S*, E*, I*)`, the Lyapunov function is
`V(S, E, I) = Φ_h(S) + Φ_id(E) + B Φ_g(I)`, where `Φ_φ(y) = ∫_{y*}^y (1 - φ(y*) / φ(σ)) dσ`; up to a
constant it is the source's (4.4) with `C = 1`, since `Φ_id(E) = E - E* - E* log (E / E*)`. Along
the field, at `S, E, I > 0`, its derivative is `-μ (S - S*) (1 - h(S*) / h(S))` plus `-h(S*) g(I*)`
times `p + q + r - 3 + (g(I*) - g(I)) (g(I) I* - g(I*) I) / (g(I) g(I*) I*)`, with
`p = h(S*) / h(S)`, `q = h(S) g(I) E* / (h(S*) g(I*) E)` and `r = g(I*) E / (g(I) E*)`, the source's
formula (proof of Theorem 4.1(i), p. 124). Since `p q r = 1`, `p + q + r ≥ 3`
(`SEIRVital.three_le_add_of_mul_eq_one`), and the last term is nonnegative by (4.5)
(`seir_endemic_lyapunov_deriv_le`). Along a solution in the closed orthant, `E(0) > 0` keeps `E`
positive and `I(0) > 0` keeps `I` positive (`seir_snd_pos`, `seir_thd_pos`, from
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt`), so that with
`E(0) + I(0) > 0` the three fractions are positive at every time `t > 0` (`seir_pos_of_add_pos`),
and `S + E + I` stays bounded (`seir_sum_le`). Lyapunov stability follows from the behaviour of the
three integral terms near `(S*, E*, I*)` (`seir_endemic_lyapunovStable`). For attraction, take a
solution with two-sided derivatives whose three fractions stay positive. The dissipation gives
`S → S*`. The derivatives of `S`, `E` and `I` are bounded, so `S'` and `I'` are uniformly continuous
on `[0, ∞)`, and Barbălat's lemma `MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn`
gives first `S' → 0`, so that `h(S) g(I) → μ - μ S* = h(S*) g(I*)` and `I → I*`, then `I' → 0`, so
that `θ E → (δ + μ) I* = θ E*` (`seir_endemic_tendsto_of_pos`). Any other solution with
`E(0) + I(0) > 0` is treated from time `1` on (`seir_endemic_tendsto`).

The lemmas on the Lyapunov integral take any function `φ` continuous, positive and strictly
increasing on `(0, ∞)`, so that they apply to `h` and to `g` alike.
Supporting public lemmas: `Incidence.h_pos`, `Incidence.g_pos`, `Incidence.h_nonneg`,
`Incidence.g_nonneg`, `Incidence.h_le`, `Incidence.g_le`, `Incidence.continuousAt_h`,
`Incidence.continuousAt_g`, `Incidence.continuousOn_h_Ioi`, `Incidence.strictMonoOn_h_Ioi`,
`Incidence.g_le_slopeAtZero_mul`, `lyapunovIntegral_id_eq_volterra`, `sir_eq_of_field_eq_zero`,
`sir_lyapunov_deriv_le`, `sir_dissipation_nonneg`, `sir_hasDerivWithinAt_fst`,
`sir_hasDerivWithinAt_snd`, `sir_fst_pos`, `sir_hasDerivWithinAt_lyapunov`,
`sir_lyapunov_antitoneOn`, `sir_lyapunovStable`, `sir_tendsto_of_fst_pos`, `sir_tendsto`,
`Incidence.continuousOn_g_Ioi`, `Incidence.strictMonoOn_g_Ioi`, `Incidence.g_mul_le_g_mul`,
`Incidence.g_cross_nonneg`, `sir_exists_endemic`, `sir_endemic_lyapunov_deriv_le`, `sir_snd_pos`,
`sir_fst_add_snd_le`, `sir_endemic_hasDerivWithinAt_lyapunov`, `sir_endemic_lyapunov_antitoneOn`,
`sir_pos_of_pos`, `sir_endemic_lyapunovStable`, `sir_endemic_tendsto_of_pos`, `sir_endemic_tendsto`,
`susceptible_le`, `abs_susceptible_deriv_le`, `seir_eq_of_field_eq_zero`, `seir_lyapunov_deriv_le`,
`seir_hasDerivWithinAt_fst`, `seir_hasDerivWithinAt_snd`, `seir_hasDerivWithinAt_thd`,
`seir_fst_pos`, `seir_hasDerivWithinAt_lyapunov`, `seir_lyapunov_antitoneOn`, `seir_lyapunovStable`,
`seir_tendsto_of_fst_pos`, `seir_tendsto`, `seir_exists_endemic`, `seir_endemic_lyapunov_deriv_le`,
`seir_snd_pos`, `seir_thd_pos`, `seir_pos_of_add_pos`, `seir_pos_of_pos`, `seir_sum_le`,
`seir_endemic_hasDerivWithinAt_lyapunov`, `seir_endemic_lyapunov_antitoneOn`,
`seir_endemic_lyapunovStable`, `seir_endemic_tendsto_of_pos` and `seir_endemic_tendsto`.

## References

* A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
  models", Math. Med. Biol. 22 (2005) 113–128, the published version, read in the Oxford Research
  Archive's open copy: conditions (2.1)–(2.4) (pp. 114–115), Eqs. (3.1) (p. 116), (3.5) (p. 117),
  (3.6) (p. 119), (3.7) (p. 120) and (4.1)–(4.5) (pp. 122–124), Lemmas 3.3 (p. 117) and 3.8
  (p. 120), and Theorem 4.1 (p. 123) with its proof (pp. 123–126).
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Analysis.ODE.LyapunovIntegral

namespace Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability

/-- **Adapted incidence hypotheses.** `h` and `g` are `C¹` on `[0, ∞)`, vanish at `0` and are
strictly increasing on `[0, ∞)`, and `g` is concave on `[0, ∞)`.

The source's version: conditions (2.1)–(2.3) on the incidence `f(S, I) = h(S) g(I)`, a function
continuous together with its derivatives: `f` vanishes when `S = 0` or `I = 0`, and for all
`S, I > 0` it has positive partial derivatives in `S` and in `I` and satisfies `∂²f/∂I² ≤ 0`;
neither set of conditions implies the other.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 2, conditions (2.1)–(2.3), p. 114. -/
structure Incidence (h g : ℝ → ℝ) : Prop where
  contDiffOn_h : ContDiffOn ℝ 1 h (Set.Ici 0)
  contDiffOn_g : ContDiffOn ℝ 1 g (Set.Ici 0)
  h_zero : h 0 = 0
  g_zero : g 0 = 0
  strictMonoOn_h : StrictMonoOn h (Set.Ici 0)
  strictMonoOn_g : StrictMonoOn g (Set.Ici 0)
  concaveOn_g : ConcaveOn ℝ (Set.Ici 0) g

/-- **Right slope at `0`.** The right derivative `g'(0)` of `g` at `0`: the derivative of `g` at
`0` within `[0, ∞)`, read as `0` when it does not exist.

The source's version: the derivative `∂g(0)/∂I` of `g` at `0`, as in its proof of
Theorem 4.1(ii).

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): proof of Theorem 4.1(ii), p. 126, and condition
(2.4), p. 115, which asks that `∂f/∂I` be positive and finite. -/
noncomputable def slopeAtZero (g : ℝ → ℝ) : ℝ :=
  derivWithin g (Set.Ici 0) 0

/-- **SEIR vector field.** The vector field
`(μ - h(S) g(I) - μ S, h(S) g(I) - (θ + μ) E, θ E - (δ + μ) I)` of system (4.2) at `(S, E, I)`,
for all real `S`, `E` and `I`.

The source's version: system (4.2) for the fractions `S, E, I ≥ 0` of a population of size `1`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, Eq. (4.2), p. 122. -/
noncomputable def seirField (h g : ℝ → ℝ) (μ δ θ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (μ - h x.1 * g x.2.2 - μ * x.1, h x.1 * g x.2.2 - (θ + μ) * x.2.1,
    θ * x.2.1 - (δ + μ) * x.2.2)

/-- **SIR vector field.** The vector field `(μ - h(S) g(I) - μ S, h(S) g(I) - (δ + μ) I)` of
system (4.1) at `(S, I)`, for all real `S` and `I`.

The source's version: system (4.1) for the fractions `S, I ≥ 0` of a population of size `1`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, Eq. (4.1), p. 122. -/
noncomputable def sirField (h g : ℝ → ℝ) (μ δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (μ - h x.1 * g x.2 - μ * x.1, h x.1 * g x.2 - (δ + μ) * x.2)

/-- **Basic reproduction number of the SEIR model.** `R₀ = h(1) g'(0) / (B (δ + μ))` with
`B = (θ + μ) / θ`, where `g'(0)` is `slopeAtZero g` and a quotient by `0` is read as `0`.

The source's version: `R₀ = θ ∂f(S₀, I₀, N)/∂I / ((θ + μ) (δ + μ))` (3.7), which for the
incidence `f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is
`h(1) g'(0) / (B (δ + μ))`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Eq. (3.7), p. 120, and Section 4, p. 122
(`B = (θ + μ) / θ`). -/
noncomputable def seirR0 (h g : ℝ → ℝ) (μ δ θ : ℝ) : ℝ :=
  h 1 * slopeAtZero g / ((θ + μ) / θ * (δ + μ))

/-- **Basic reproduction number of the SIR model.** `R₀ = h(1) g'(0) / (δ + μ)`, where `g'(0)` is
`slopeAtZero g` and a quotient by `0` is read as `0`.

The source's version: `R₀ = ∂f(S₀, I₀, N)/∂I / (δ + μ)` (3.5), which for the incidence
`f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is `h(1) g'(0) / (δ + μ)`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Eq. (3.5), p. 117, and Section 4, p. 122
(`B = 1`). -/
noncomputable def sirR0 (h g : ℝ → ℝ) (μ δ : ℝ) : ℝ :=
  h 1 * slopeAtZero g / (δ + μ)

/-- **Global stability within a state space.** Stability of `e` within the state space `D` of the
model: `e` is Lyapunov stable for the solutions of `x' = F x` on `[0, ∞)`
(`IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)`, with the derivative at `0` taken within
`[0, ∞)`) that stay in `D`, and attracts every such solution that starts in `A`.

The source's version: global asymptotic stability of an equilibrium in the nonnegative orthant.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Theorem 4.1, p. 123, and its proof, p. 124. -/
def GloballyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → V)
    (D A : Set V) (e : V) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ D) → dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
    ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → (∀ t, 0 ≤ t → x t ∈ D) →
      x 0 ∈ A → Tendsto x atTop (𝓝 e)

/-! ### Consequences of the incidence hypotheses -/

namespace Incidence

variable {h g : ℝ → ℝ}

theorem h_pos (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) : 0 < h S := by
  simpa [hinc.h_zero] using hinc.strictMonoOn_h (mem_Ici.2 le_rfl) (mem_Ici.2 hS.le) hS

theorem g_pos (hinc : Incidence h g) {I : ℝ} (hI : 0 < I) : 0 < g I := by
  simpa [hinc.g_zero] using hinc.strictMonoOn_g (mem_Ici.2 le_rfl) (mem_Ici.2 hI.le) hI

theorem h_nonneg (hinc : Incidence h g) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ h S := by
  rcases hS.eq_or_lt with rfl | hS
  · rw [hinc.h_zero]
  · exact (hinc.h_pos hS).le

theorem g_nonneg (hinc : Incidence h g) {I : ℝ} (hI : 0 ≤ I) : 0 ≤ g I := by
  rcases hI.eq_or_lt with rfl | hI
  · rw [hinc.g_zero]
  · exact (hinc.g_pos hI).le

theorem h_le (hinc : Incidence h g) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) : h S ≤ h T :=
  hinc.strictMonoOn_h.monotoneOn (mem_Ici.2 hS) (mem_Ici.2 (hS.trans hST)) hST

theorem g_le (hinc : Incidence h g) {I J : ℝ} (hI : 0 ≤ I) (hIJ : I ≤ J) : g I ≤ g J :=
  hinc.strictMonoOn_g.monotoneOn (mem_Ici.2 hI) (mem_Ici.2 (hI.trans hIJ)) hIJ

theorem continuousAt_h (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) : ContinuousAt h S :=
  hinc.contDiffOn_h.continuousOn.continuousAt (Ici_mem_nhds hS)

theorem continuousAt_g (hinc : Incidence h g) {I : ℝ} (hI : 0 < I) : ContinuousAt g I :=
  hinc.contDiffOn_g.continuousOn.continuousAt (Ici_mem_nhds hI)

-- `h` is continuous on `(0, ∞)`.
theorem continuousOn_h_Ioi (hinc : Incidence h g) : ContinuousOn h (Ioi 0) :=
  hinc.contDiffOn_h.continuousOn.mono Ioi_subset_Ici_self

-- `h` is strictly increasing on `(0, ∞)`.
theorem strictMonoOn_h_Ioi (hinc : Incidence h g) : StrictMonoOn h (Ioi 0) :=
  hinc.strictMonoOn_h.mono Ioi_subset_Ici_self

-- Concavity and `g(0) = 0` give `g(I) ≤ g'(0) I` for every `I ≥ 0`.
theorem g_le_slopeAtZero_mul (hinc : Incidence h g) {I : ℝ} (hI : 0 ≤ I) :
    g I ≤ slopeAtZero g * I := by
  rcases hI.eq_or_lt with rfl | hI
  · rw [hinc.g_zero, mul_zero]
  · have hd : DifferentiableWithinAt ℝ g (Ici 0) 0 :=
      hinc.contDiffOn_g.differentiableOn one_ne_zero 0 (mem_Ici.2 le_rfl)
    have hs := hinc.concaveOn_g.slope_le_derivWithin (mem_Ici.2 le_rfl) (mem_Ici.2 hI.le) hI hd
    rw [slope_def_field, hinc.g_zero, sub_zero, sub_zero, div_le_iff₀ hI] at hs
    exact hs

-- `g` is continuous on `(0, ∞)`.
theorem continuousOn_g_Ioi (hinc : Incidence h g) : ContinuousOn g (Ioi 0) :=
  hinc.contDiffOn_g.continuousOn.mono Ioi_subset_Ici_self

-- `g` is strictly increasing on `(0, ∞)`.
theorem strictMonoOn_g_Ioi (hinc : Incidence h g) : StrictMonoOn g (Ioi 0) :=
  hinc.strictMonoOn_g.mono Ioi_subset_Ici_self

-- (4.5): concavity and `g(0) = 0` make `g(I) / I` nonincreasing on `(0, ∞)`, that is,
-- `g(J) I ≤ g(I) J` for `0 < I ≤ J`.
theorem g_mul_le_g_mul (hinc : Incidence h g) {I J : ℝ} (hI : 0 < I) (hIJ : I ≤ J) :
    g J * I ≤ g I * J := by
  rcases hIJ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hJ : 0 < J := hI.trans hlt
    have hs := hinc.concaveOn_g.slope_anti (mem_Ici.2 le_rfl)
      ⟨mem_Ici.2 hI.le, fun h0 => hI.ne' h0⟩ ⟨mem_Ici.2 hJ.le, fun h0 => hJ.ne' h0⟩ hlt.le
    simp only [slope_def_field, hinc.g_zero, sub_zero] at hs
    rwa [div_le_div_iff₀ hJ hI] at hs

-- For `I, I* > 0`, `(g(I*) - g(I)) (g(I) I* - g(I*) I) ≥ 0`, by (4.5) and the monotonicity of `g`.
theorem g_cross_nonneg (hinc : Incidence h g) {I I' : ℝ} (hI : 0 < I) (hI' : 0 < I') :
    0 ≤ (g I' - g I) * (g I * I' - g I' * I) := by
  rcases le_total I I' with hle | hle
  · have h1 := hinc.g_le hI.le hle
    have h2 := hinc.g_mul_le_g_mul hI hle
    exact mul_nonneg (by linarith) (by linarith)
  · have h1 := hinc.g_le hI'.le hle
    have h2 := hinc.g_mul_le_g_mul hI' hle
    nlinarith

end Incidence

-- For `φ = id` and `a, x > 0`, the Lyapunov integral is the Volterra function
-- `SEIRVital.volterra a x = x - a - a log (x / a)` of
-- `Domains.Biology.Epidemiology.SEIRGlobalStability`.
theorem lyapunovIntegral_id_eq_volterra {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    lyapunovIntegral id a x = MathlibExt.Biology.Epidemiology.SEIRVital.volterra a x :=
  lyapunovIntegral_id ha hx

/-! ### The susceptible equation `S' = μ - h(S) G - μ S` -/

section Susceptible

variable {h g : ℝ → ℝ} {μ : ℝ}

-- Under `Incidence h g` and `μ > 0`: along a curve with `S ≥ 0` and `S' = μ - h(S) G - μ S` on
-- `[0, ∞)`, for some `G ≥ 0`, `S(t) ≤ 1 + max (S(0) - 1) 0`, since `S' ≤ μ - μ S`.
theorem susceptible_le (hinc : Incidence h g) (hμ : 0 < μ) {S G : ℝ → ℝ}
    (hS : ∀ t, 0 ≤ t → HasDerivWithinAt S (μ - h (S t) * G t - μ * S t) (Ici 0) t)
    (hS0 : ∀ t, 0 ≤ t → 0 ≤ S t) (hG : ∀ t, 0 ≤ t → 0 ≤ G t) {t : ℝ} (ht : 0 ≤ t) :
    S t ≤ 1 + max (S 0 - 1) 0 := by
  have hb := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
    (f := S) (f' := fun s => μ - h (S s) * G s - μ * S s) (t₀ := 0) (K := μ) (k := μ) hμ
    (fun s hs => (hS s hs).continuousWithinAt) (fun s hs => (hS s hs).mono (Ici_subset_Ici.2 hs))
    (fun s hs => by nlinarith [mul_nonneg (hinc.h_nonneg (hS0 s hs)) (hG s hs)]) ht
  have hexp : Real.exp (-(μ * (t - 0))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmax : 0 ≤ max (S 0 - μ / μ) 0 := le_max_right _ _
  rw [div_self hμ.ne'] at hb hmax
  have := mul_le_mul_of_nonneg_left hexp hmax
  linarith

-- Under `Incidence h g` and `μ > 0`: with `0 ≤ S ≤ B` and `0 ≤ G ≤ C`,
-- `|μ - h(S) G - μ S| ≤ μ + μ B + h(B) C`.
theorem abs_susceptible_deriv_le (hinc : Incidence h g) (hμ : 0 < μ) {S G B C : ℝ} (hS : 0 ≤ S)
    (hSB : S ≤ B) (hG : 0 ≤ G) (hGC : G ≤ C) : |μ - h S * G - μ * S| ≤ μ + μ * B + h B * C := by
  have hhS : h S ≤ h B := hinc.h_le hS hSB
  have hhS0 := hinc.h_nonneg hS
  have hprod : h S * G ≤ h B * C := mul_le_mul hhS hGC hG (hhS0.trans hhS)
  have hprod0 : 0 ≤ h S * G := mul_nonneg hhS0 hG
  have hμS : μ * S ≤ μ * B := mul_le_mul_of_nonneg_left hSB hμ.le
  have hμS0 : 0 ≤ μ * S := mul_nonneg hμ.le hS
  rw [abs_le]
  constructor <;> linarith

end Susceptible

/-! ### The SIR model

The comments in this section assume the standing hypotheses `Incidence h g`, `μ > 0` and `δ ≥ 0`;
each lemma takes those it uses as arguments. -/

section SIR

variable {h g : ℝ → ℝ} {μ δ : ℝ}

-- When `R₀ ≤ 1`, `(1, 0)` is the only zero of the SIR field in the closed nonnegative quadrant.
theorem sir_eq_of_field_eq_zero (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {e : ℝ × ℝ} (h1 : 0 ≤ e.1) (h2 : 0 ≤ e.2)
    (he : sirField h g μ δ e = 0) : e = (1, 0) := by
  have hf1 : μ - h e.1 * g e.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have hf2 : h e.1 * g e.2 - (δ + μ) * e.2 = 0 := congrArg Prod.snd he
  have hδμ : 0 < δ + μ := by linarith
  have hsum : μ * (1 - e.1) = (δ + μ) * e.2 := by linarith
  have hI : e.2 = 0 := by
    by_contra hne
    have hIpos : 0 < e.2 := lt_of_le_of_ne h2 (Ne.symm hne)
    have hS1 : e.1 < 1 := by
      have : 0 < μ * (1 - e.1) := by rw [hsum]; positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    have hh : h e.1 < h 1 := hinc.strictMonoOn_h (mem_Ici.2 h1) (mem_Ici.2 zero_le_one) hS1
    have hg := hinc.g_pos hIpos
    have hgle := hinc.g_le_slopeAtZero_mul h2
    have hR : h 1 * slopeAtZero g ≤ δ + μ := by
      unfold sirR0 at hR0
      rwa [div_le_one hδμ] at hR0
    have h1pos : 0 < h 1 := hinc.h_pos one_pos
    have e1 : h e.1 * g e.2 < h 1 * g e.2 := mul_lt_mul_of_pos_right hh hg
    have e2 : h 1 * g e.2 ≤ h 1 * (slopeAtZero g * e.2) := mul_le_mul_of_nonneg_left hgle h1pos.le
    have e3 : h 1 * (slopeAtZero g * e.2) ≤ (δ + μ) * e.2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR h2
    linarith
  have hS : e.1 = 1 := by
    rw [hI, mul_zero] at hsum
    have : 1 - e.1 = 0 := (mul_eq_zero.1 hsum).resolve_left hμ.ne'
    linarith
  exact Prod.ext hS hI

-- When `R₀ ≤ 1`, the derivative of the Lyapunov function along the field at `(S, I)` with `S > 0`
-- and `I ≥ 0` is at most `-μ (S - 1) (1 - h(1) / h(S))`.
theorem sir_lyapunov_deriv_le (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {S I : ℝ} (hS : 0 < S) (hI : 0 ≤ I) :
    (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (δ + μ) * I) ≤
      -(μ * ((S - 1) * (1 - h 1 / h S))) := by
  have hR : h 1 * slopeAtZero g ≤ δ + μ := by
    unfold sirR0 at hR0
    rwa [div_le_one (by linarith)] at hR0
  have h1pos := hinc.h_pos one_pos
  have hcancel : h 1 / h S * h S = h 1 := div_mul_cancel₀ _ (hinc.h_pos hS).ne'
  have key : (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (δ + μ) * I) =
      -(μ * ((S - 1) * (1 - h 1 / h S))) + (h 1 * g I - (δ + μ) * I) := by
    linear_combination (g I) * hcancel
  have hgI : h 1 * g I ≤ (δ + μ) * I :=
    calc h 1 * g I ≤ h 1 * (slopeAtZero g * I) :=
          mul_le_mul_of_nonneg_left (hinc.g_le_slopeAtZero_mul hI) h1pos.le
      _ = h 1 * slopeAtZero g * I := by ring
      _ ≤ (δ + μ) * I := mul_le_mul_of_nonneg_right hR hI
  linarith

-- `(S - 1) (1 - h(1) / h(S)) ≥ 0` for `S > 0`.
theorem sir_dissipation_nonneg (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) :
    0 ≤ (S - 1) * (1 - h 1 / h S) :=
  mul_one_sub_div_nonneg (fun _ hs => hinc.h_pos hs) hinc.strictMonoOn_h_Ioi one_pos hS

-- When `R₀ > 1`, the SIR field has exactly one zero with `S ≥ 0` and `I > 0`, and both its
-- coordinates are positive. At such a zero, `S = 1 - c I` with `c = (δ + μ) / μ`, and
-- `h(1 - c I) g(I) = (δ + μ) I`; the quotient `h(1 - c I) g(I) / I` decreases strictly on
-- `(0, 1 / c]`, tends to `h(1) g'(0) > δ + μ` as `I → 0` and vanishes at `1 / c`.
theorem sir_exists_endemic (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : 1 < sirR0 h g μ δ) :
    ∃ e : ℝ × ℝ, 0 < e.1 ∧ 0 < e.2 ∧ sirField h g μ δ e = 0 ∧
      ∀ e' : ℝ × ℝ, 0 ≤ e'.1 → 0 < e'.2 → sirField h g μ δ e' = 0 → e' = e := by
  have hδμ : 0 < δ + μ := by linarith
  set c := (δ + μ) / μ with hc
  have hcpos : 0 < c := div_pos hδμ hμ
  have hcμ : c * μ = δ + μ := div_mul_cancel₀ _ hμ.ne'
  -- `h(1 - c I) g(I) / I` decreases strictly on `(0, 1 / c]`
  have hdec : ∀ I J, 0 < I → I < J → c * J ≤ 1 →
      h (1 - c * J) * g J * I < h (1 - c * I) * g I * J := by
    intro I J hI hIJ hJc
    have hJ : 0 < J := hI.trans hIJ
    have h1 : 0 ≤ 1 - c * J := by linarith
    have h2 : 1 - c * J < 1 - c * I := by nlinarith
    have hh : h (1 - c * J) < h (1 - c * I) :=
      hinc.strictMonoOn_h (mem_Ici.2 h1) (mem_Ici.2 (h1.trans h2.le)) h2
    have hh0 : 0 ≤ h (1 - c * J) := hinc.h_nonneg h1
    have hg := hinc.g_mul_le_g_mul hI hIJ.le
    have hgJ : 0 < g J * I := mul_pos (hinc.g_pos hJ) hI
    calc h (1 - c * J) * g J * I = h (1 - c * J) * (g J * I) := by ring
      _ < h (1 - c * I) * (g J * I) := mul_lt_mul_of_pos_right hh hgJ
      _ ≤ h (1 - c * I) * (g I * J) := mul_le_mul_of_nonneg_left hg (hh0.trans hh.le)
      _ = h (1 - c * I) * g I * J := by ring
  -- a zero with `S ≥ 0` and `I > 0` has `S = 1 - c I`, `c I ≤ 1` and
  -- `h(1 - c I) g(I) = (δ + μ) I`
  have hchar : ∀ e : ℝ × ℝ, 0 ≤ e.1 → 0 < e.2 → sirField h g μ δ e = 0 →
      e.1 = 1 - c * e.2 ∧ c * e.2 ≤ 1 ∧ h (1 - c * e.2) * g e.2 = (δ + μ) * e.2 := by
    intro e h1 h2 he
    have hf1 : μ - h e.1 * g e.2 - μ * e.1 = 0 := congrArg Prod.fst he
    have hf2 : h e.1 * g e.2 - (δ + μ) * e.2 = 0 := congrArg Prod.snd he
    have hS : e.1 = 1 - c * e.2 := by
      have hm : μ * (e.1 - (1 - c * e.2)) = 0 := by
        linear_combination -hf1 - hf2 + e.2 * hcμ
      have := (mul_eq_zero.1 hm).resolve_left hμ.ne'
      linarith
    refine ⟨hS, by linarith, ?_⟩
    rw [← hS]
    linarith
  -- existence: `h(1 - c I) g(I) > (δ + μ) I` near `0`, then the intermediate value theorem
  have hR : δ + μ < h 1 * slopeAtZero g := by
    unfold sirR0 at hR0
    rwa [one_lt_div hδμ] at hR0
  have hgd : HasDerivWithinAt g (slopeAtZero g) (Ici 0) 0 :=
    (hinc.contDiffOn_g.differentiableOn one_ne_zero 0 (mem_Ici.2 le_rfl)).hasDerivWithinAt
  have hslope : Tendsto (fun I => g I / I) (𝓝[>] 0) (𝓝 (slopeAtZero g)) := by
    have := (hasDerivWithinAt_iff_tendsto_slope.1 hgd).mono_left
      (nhdsWithin_mono _ fun I hI =>
        ⟨mem_Ici.2 (mem_Ioi.1 hI).le, fun h0 => (mem_Ioi.1 hI).ne' (mem_singleton_iff.1 h0)⟩)
    refine this.congr fun I => ?_
    rw [slope_def_field, hinc.g_zero, sub_zero, sub_zero]
  have hh1 : Tendsto (fun I => h (1 - c * I)) (𝓝[>] 0) (𝓝 (h 1)) := by
    have hlin : Tendsto (fun I : ℝ => 1 - c * I) (𝓝 0) (𝓝 (1 - c * 0)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, sub_zero] at hlin
    exact (hinc.continuousAt_h one_pos).tendsto.comp (hlin.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ I in 𝓝[>] (0 : ℝ), δ + μ < h (1 - c * I) * (g I / I) ∧ I ∈ Ioo 0 (1 / c) :=
    ((hh1.mul hslope).eventually (lt_mem_nhds hR)).and (Ioo_mem_nhdsGT (one_div_pos.2 hcpos))
  obtain ⟨I₀, hI₀, hI₀mem⟩ := hev.exists
  have hI₀pos : 0 < I₀ := hI₀mem.1
  set F : ℝ → ℝ := fun I => h (1 - c * I) * g I - (δ + μ) * I with hF
  have hF₀ : 0 < F I₀ := by
    have := mul_lt_mul_of_pos_right hI₀ hI₀pos
    rw [mul_assoc, div_mul_cancel₀ _ hI₀pos.ne'] at this
    simp only [hF]
    linarith
  have hF₁ : F (1 / c) < 0 := by
    simp only [hF]
    rw [mul_one_div_cancel hcpos.ne', sub_self, hinc.h_zero, zero_mul, zero_sub, neg_lt_zero]
    exact mul_pos hδμ (one_div_pos.2 hcpos)
  have hFc : ContinuousOn F (Icc I₀ (1 / c)) := by
    have hhc : ContinuousOn (fun I => h (1 - c * I)) (Icc I₀ (1 / c)) := by
      refine hinc.contDiffOn_h.continuousOn.comp
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun I hI => ?_
      have := hI.2
      rw [le_div_iff₀ hcpos, mul_comm] at this
      exact mem_Ici.2 (show 0 ≤ 1 - c * I by linarith)
    have hgc : ContinuousOn g (Icc I₀ (1 / c)) :=
      hinc.contDiffOn_g.continuousOn.mono fun I hI => mem_Ici.2 (hI₀pos.le.trans hI.1)
    exact (hhc.mul hgc).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨I', hI'mem, hFI'⟩ := intermediate_value_Ioo' hI₀mem.2.le hFc ⟨hF₁, hF₀⟩
  have hI'pos : 0 < I' := hI₀pos.trans hI'mem.1
  have hcI' : c * I' < 1 := by
    have := hI'mem.2
    rwa [lt_div_iff₀ hcpos, mul_comm] at this
  have hFI'' : h (1 - c * I') * g I' = (δ + μ) * I' := by
    simp only [hF] at hFI'
    linarith
  refine ⟨(1 - c * I', I'), show 0 < 1 - c * I' by linarith, hI'pos, ?_,
    fun e' h1 h2 he' => ?_⟩
  · ext
    · simp only [sirField, Prod.fst_zero]
      linear_combination -hFI'' + I' * hcμ
    · simp only [sirField, Prod.snd_zero]
      linarith
  · obtain ⟨hS, hcI, heq⟩ := hchar e' h1 h2 he'
    have hI : e'.2 = I' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hdec e'.2 I' h2 hlt hcI'.le
        rw [hFI'', heq] at this
        nlinarith
      · have := hdec I' e'.2 hI'pos hlt hcI
        rw [hFI'', heq] at this
        nlinarith
    exact Prod.ext (by rw [hS, hI]) hI

-- At a zero `(S*, I*)` of the field with `S*, I* > 0`, the derivative of the endemic Lyapunov
-- function `∫_{S*}^S (1 - h(S*) / h) + ∫_{I*}^I (1 - g(I*) / g)` along the field at `(S, I)` with
-- `S, I > 0` is at most `-μ (S - S*) (1 - h(S*) / h(S))`: the rest is `-h(S*) g(I*)` times
-- `(h(S) - h(S*))² / (h(S) h(S*)) + (g(I*) - g(I)) (g(I) I* - g(I*) I) / (g(I) g(I*) I*) ≥ 0`.
theorem sir_endemic_lyapunov_deriv_le (hinc : Incidence h g) {e : ℝ × ℝ} (he1 : 0 < e.1)
    (he2 : 0 < e.2) (he : sirField h g μ δ e = 0) {S I : ℝ} (hS : 0 < S) (hI : 0 < I) :
    (1 - h e.1 / h S) * (μ - h S * g I - μ * S) +
        (1 - g e.2 / g I) * (h S * g I - (δ + μ) * I) ≤
      -(μ * ((S - e.1) * (1 - h e.1 / h S))) := by
  have e1 : μ - h e.1 * g e.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have e2 : h e.1 * g e.2 - (δ + μ) * e.2 = 0 := congrArg Prod.snd he
  have ha := hinc.h_pos hS
  have ha' := hinc.h_pos he1
  have hb := hinc.g_pos hI
  have hb' := hinc.g_pos he2
  have hδμ : δ + μ = h e.1 * g e.2 / e.2 := by
    rw [eq_div_iff he2.ne']
    linarith
  have step1 : (1 - h e.1 / h S) * (μ - h S * g I - μ * S) +
        (1 - g e.2 / g I) * (h S * g I - (δ + μ) * I) + μ * ((S - e.1) * (1 - h e.1 / h S)) =
      (1 - h e.1 / h S) * (h e.1 * g e.2 - h S * g I) +
        (1 - g e.2 / g I) * (h S * g I - (δ + μ) * I) := by
    linear_combination (1 - h e.1 / h S) * e1
  have step2 : (1 - h e.1 / h S) * (h e.1 * g e.2 - h S * g I) +
        (1 - g e.2 / g I) * (h S * g I - h e.1 * g e.2 / e.2 * I) =
      -(h e.1 * g e.2) * ((h S - h e.1) ^ 2 / (h S * h e.1) +
        (g e.2 - g I) * (g I * e.2 - g e.2 * I) / (g I * g e.2 * e.2)) := by
    field_simp
    ring
  have hX : 0 ≤ (h S - h e.1) ^ 2 / (h S * h e.1) := by positivity
  have hY : 0 ≤ (g e.2 - g I) * (g I * e.2 - g e.2 * I) / (g I * g e.2 * e.2) :=
    div_nonneg (hinc.g_cross_nonneg hI he2) (by positivity)
  have hK := mul_nonneg (mul_pos ha' hb').le (add_nonneg hX hY)
  rw [hδμ] at step1 ⊢
  linarith

section Curve

variable {x : ℝ → ℝ × ℝ}

theorem sir_hasDerivWithinAt_fst (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).1) (μ - h (x t).1 * g (x t).2 - μ * (x t).1) (Ici 0) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))

theorem sir_hasDerivWithinAt_snd (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).2) (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2) (Ici 0) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))

-- Along a solution in the closed quadrant, the susceptible fraction is positive at every `t > 0`.
theorem sir_fst_pos (hinc : Incidence h g) (hμ : 0 < μ)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) {t : ℝ} (ht : 0 < t) :
    0 < (x t).1 :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
    (fun s hs => (hD s hs).1) ((sir_hasDerivWithinAt_fst hx ht.le).hasDerivAt (Ici_mem_nhds ht)) ht
    fun h0 => by rw [h0, hinc.h_zero]; simpa using hμ

-- The Lyapunov function `V(S, I) = ∫₁ˢ (1 - h(1) / h(σ)) dσ + I` of the source, along a solution,
-- at a time with `S > 0`.
theorem sir_hasDerivWithinAt_lyapunov (hinc : Incidence h g)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (x t).1) :
    HasDerivWithinAt (fun s => lyapunovIntegral h 1 (x s).1 + (x s).2)
      ((1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
        (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2)) (Ici 0) t := by
  have h1 : HasDerivAt (lyapunovIntegral h 1) (1 - h 1 / h (x t).1) (x t).1 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_h_Ioi (fun _ hs => hinc.h_pos hs) one_pos hS
  have h2 : HasDerivWithinAt (fun s => lyapunovIntegral h 1 (x s).1)
      ((1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1)) (Ici 0) t :=
    HasDerivAt.comp_hasDerivWithinAt_of_eq t h1 (sir_hasDerivWithinAt_fst hx ht) rfl
  exact h2.add (sir_hasDerivWithinAt_snd hx ht)

-- When `R₀ ≤ 1`, the Lyapunov function is nonincreasing along a solution in the closed quadrant
-- with `S(0) > 0`.
theorem sir_lyapunov_antitoneOn (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h0 : 0 < (x 0).1) :
    AntitoneOn (fun t => lyapunovIntegral h 1 (x t).1 + (x t).2) (Ici 0) := by
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  intro s hs t _ hst
  have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) hs hst
    (fun τ hτ => sir_hasDerivWithinAt_lyapunov hinc hx hτ (hS τ hτ)) fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      have h1 := sir_lyapunov_deriv_le hinc hμ hδ hR0 (hS τ hτ0) (hD τ hτ0).2
      have h2 := mul_nonneg hμ.le (sir_dissipation_nonneg hinc (hS τ hτ0))
      linarith
  linarith

-- When `R₀ ≤ 1`, `(1, 0)` is Lyapunov stable for the solutions in the closed quadrant.
theorem sir_lyapunovStable (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) :
    ∀ ε > 0, ∃ δ' > 0, ∀ x : ℝ → ℝ × ℝ,
      IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) → dist (x 0) (1, 0) < δ' →
        ∀ t, 0 ≤ t → dist (x t) (1, 0) < ε := by
  intro ε hε
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  set ε' := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hm1 := lyapunovIntegral_pos hc hp hm one_pos (x := 1 - ε') (by linarith) (by linarith)
  have hm2 := lyapunovIntegral_pos hc hp hm one_pos (x := 1 + ε') (by linarith) (by linarith)
  set m := min ε' (min (lyapunovIntegral h 1 (1 - ε')) (lyapunovIntegral h 1 (1 + ε'))) with hmdef
  have hmpos : 0 < m := lt_min hε'pos (lt_min hm1 hm2)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt (m / 2) (by positivity)
  refine ⟨min δ₁ (min (m / 2) (1 / 2)), by positivity, fun x hx hD hx0 t ht => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx0 ⊢
  obtain ⟨hS0, hI0⟩ := max_lt_iff.1 hx0
  have hS0δ : |(x 0).1 - 1| < δ₁ := hS0.trans_le (min_le_left _ _)
  have hS0h : |(x 0).1 - 1| < 1 / 2 := hS0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hI0m : |(x 0).2 - 0| < m / 2 := hI0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h0 : 0 < (x 0).1 := by
    have := (abs_lt.1 hS0h).1
    linarith
  have hΦ0 : lyapunovIntegral h 1 (x 0).1 < m / 2 := by
    have := hcont (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hW0 : lyapunovIntegral h 1 (x 0).1 + (x 0).2 < m := by
    have := (abs_lt.1 hI0m).2
    linarith
  have hS : 0 < (x t).1 := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  have hIt : 0 ≤ (x t).2 := (hD t ht).2
  have hWt : lyapunovIntegral h 1 (x t).1 + (x t).2 < m :=
    (sir_lyapunov_antitoneOn hinc hμ hδ hR0 hx hD h0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht).trans_lt
      hW0
  have hΦt := lyapunovIntegral_nonneg hc hp hm one_pos hS
  have hm_le : m ≤ ε' := min_le_left _ _
  have hm_le1 : m ≤ lyapunovIntegral h 1 (1 - ε') := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le2 : m ≤ lyapunovIntegral h 1 (1 + ε') := (min_le_right _ _).trans (min_le_right _ _)
  refine max_lt ((abs_sub_lt_of_lyapunovIntegral_lt hc hp hm one_pos hε'pos (by linarith) hS
    (by linarith) (by linarith)).trans_le hε'ε) ?_
  rw [sub_zero, abs_of_nonneg hIt]
  linarith

-- When `R₀ ≤ 1`, every solution in the closed quadrant with `S(0) > 0` tends to `(1, 0)`.
theorem sir_tendsto_of_fst_pos (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {x : ℝ → ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h0 : 0 < (x 0).1) :
    Tendsto x atTop (𝓝 (1, 0)) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  have h1pos : 0 < h 1 := hinc.h_pos one_pos
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  have hI : ∀ t, 0 ≤ t → 0 ≤ (x t).2 := fun t ht => (hD t ht).2
  -- the Lyapunov function `W = V ∘ x` and its dissipation
  set W : ℝ → ℝ := fun t => lyapunovIntegral h 1 (x t).1 + (x t).2 with hW
  set W' : ℝ → ℝ := fun t => (1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
    (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2) with hW'
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t := fun t ht =>
    sir_hasDerivWithinAt_lyapunov hinc hx ht (hS t ht)
  have hWle : ∀ t, 0 ≤ t → W' t ≤ -(μ * (((x t).1 - 1) * (1 - h 1 / h (x t).1))) := fun t ht =>
    sir_lyapunov_deriv_le hinc hμ hδ hR0 (hS t ht) (hI t ht)
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht =>
    add_nonneg (lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)) (hI t ht)
  have hanti : AntitoneOn W (Ici 0) := sir_lyapunov_antitoneOn hinc hμ hδ hR0 hx hD h0
  -- bounds: `S ≤ 1 + max (S(0) - 1) 0` (`susceptible_le`), `I ≤ W(0)`, and a bound on `|S'|`
  -- (`abs_susceptible_deriv_le`)
  set S' : ℝ → ℝ := fun t => μ - h (x t).1 * g (x t).2 - μ * (x t).1 with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (x s).1) (S' t) (Ici 0) t := fun t ht =>
    sir_hasDerivWithinAt_fst hx ht
  have hSB : ∀ t, 0 ≤ t → (x t).1 ≤ 1 + max ((x 0).1 - 1) 0 := fun t ht =>
    susceptible_le (G := fun s => g (x s).2) hinc hμ hSw (fun s hs => (hS s hs).le)
      (fun s hs => hinc.g_nonneg (hI s hs)) ht
  have hIle : ∀ t, 0 ≤ t → (x t).2 ≤ W 0 := fun t ht => by
    have h1 : lyapunovIntegral h 1 (x t).1 + (x t).2 ≤ W 0 :=
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 := lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)
    linarith
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ μ + μ * (1 + max ((x 0).1 - 1) 0) +
      h (1 + max ((x 0).1 - 1) 0) * g (W 0) := fun t ht =>
    abs_susceptible_deriv_le hinc hμ (hS t ht).le (hSB t ht) (hinc.g_nonneg (hI t ht))
      (hinc.g_le (hI t ht) (hIle t ht))
  -- the susceptible fraction tends to `1`, and `W` converges, to some `L ≥ 0`
  obtain ⟨hS1, L, hL0, hWL⟩ := tendsto_of_dissipation hp hm one_pos hμ hSw hS hSM hWw hW0 hWle
  -- the infective fraction tends to `L`
  have hΦ1 : Tendsto (fun t => lyapunovIntegral h 1 (x t).1) atTop (𝓝 0) := by
    have := ((hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt.tendsto).comp hS1
    rwa [lyapunovIntegral_self] at this
  have hIL : Tendsto (fun t => (x t).2) atTop (𝓝 L) := by
    have := hWL.sub hΦ1
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hW]
    ring
  -- `L = 0`: otherwise the derivative of `S` would tend to a negative limit
  have hL : L = 0 := by
    by_contra hL0'
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL0')
    have hgL := hinc.g_pos hLpos
    have hS'lim : Tendsto S' atTop (𝓝 (μ - h 1 * g L - μ * 1)) := by
      have hh := ((hinc.continuousAt_h one_pos).tendsto).comp hS1
      have hg := ((hinc.continuousAt_g hLpos).tendsto).comp hIL
      exact (tendsto_const_nhds.sub (hh.mul hg)).sub (hS1.const_mul μ)
    set c := h 1 * g L / 2 with hc
    have hcpos : 0 < c := by positivity
    have hlt : μ - h 1 * g L - μ * 1 < -c := by
      rw [hc]
      nlinarith [mul_pos h1pos hgL]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hS'lim.eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hT1 : T ≤ T + (x T).1 / c + 1 := by
      have := div_pos (hS T hT0) hcpos
      linarith
    have hdrop := le_sub_of_deriv_le (f := fun s => (x s).1) (w := S') (c := c) hT0 hT1 hSw
      fun τ hτ => (hT τ hτ.1).1.le
    have hpos := hS (T + (x T).1 / c + 1) (hT0.trans hT1)
    have heq : c * (T + (x T).1 / c + 1 - T) = (x T).1 + c := by
      field_simp
      ring
    linarith
  have hI0 : Tendsto (fun t => (x t).2) atTop (𝓝 0) := by
    simpa [hL] using hIL
  exact hS1.prodMk_nhds hI0

-- When `R₀ ≤ 1`, every solution in the closed quadrant tends to `(1, 0)`: from time `1` on, the
-- susceptible fraction is positive.
theorem sir_tendsto (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hR0 : sirR0 h g μ δ ≤ 1)
    {x : ℝ → ℝ × ℝ} (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) :
    Tendsto x atTop (𝓝 (1, 0)) := by
  have hyc : IsIntegralCurveOn (fun t => x (t + 1)) (fun _ => sirField h g μ δ) (Ici 0) :=
    (hx.comp_add 1).mono fun t ht => by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
      exact mem_Ici.2 (by linarith [mem_Ici.1 ht])
  have hy0 : 0 < (x (0 + 1)).1 := by
    rw [zero_add]
    exact sir_fst_pos hinc hμ hx hD one_pos
  have hlim := sir_tendsto_of_fst_pos hinc hμ hδ hR0 hyc (fun t ht => hD (t + 1) (by linarith)) hy0
  exact (tendsto_map'_iff.2 hlim).mono_left (map_add_atTop_eq (1 : ℝ)).ge

-- Along a solution in the closed quadrant with `I(0) > 0`, the infective fraction stays positive,
-- since `e^{(δ + μ) t} I(t)` is nondecreasing.
theorem sir_snd_pos (hinc : Incidence h g)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h0 : 0 < (x 0).2) {t : ℝ}
    (ht : 0 ≤ t) : 0 < (x t).2 :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (u := fun s => (x s).2) (k := δ + μ) (fun s hs => sir_hasDerivWithinAt_snd hx hs)
    (fun s hs => by
      have := mul_nonneg (hinc.h_nonneg (hD s hs).1) (hinc.g_nonneg (hD s hs).2)
      linarith) h0 ht

-- Along a solution in the closed quadrant, `S(t) + I(t) ≤ 1 + max (S(0) + I(0) - 1) 0`, since
-- `(S + I)' = μ - μ S - (δ + μ) I ≤ μ - μ (S + I)`.
theorem sir_fst_add_snd_le (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) {t : ℝ} (ht : 0 ≤ t) :
    (x t).1 + (x t).2 ≤ 1 + max ((x 0).1 + (x 0).2 - 1) 0 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (x s).1 + (x s).2)
      (μ - μ * (x s).1 - (δ + μ) * (x s).2) (Ici 0) s := fun s hs => by
    convert (sir_hasDerivWithinAt_fst hx hs).add (sir_hasDerivWithinAt_snd hx hs) using 1
    ring
  have hb := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
    (f := fun s => (x s).1 + (x s).2) (f' := fun s => μ - μ * (x s).1 - (δ + μ) * (x s).2)
    (t₀ := 0) (K := μ) (k := μ) hμ (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s hs).mono (Ici_subset_Ici.2 hs))
    (fun s hs => by nlinarith [mul_nonneg hδ (hD s hs).2]) ht
  have hexp : Real.exp (-(μ * (t - 0))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmax : 0 ≤ max ((x 0).1 + (x 0).2 - μ / μ) 0 := le_max_right _ _
  rw [div_self hμ.ne'] at hb hmax
  have := mul_le_mul_of_nonneg_left hexp hmax
  linarith

-- The endemic Lyapunov function `∫_{S*}^S (1 - h(S*) / h) + ∫_{I*}^I (1 - g(I*) / g)` along a
-- solution, at a time with `S, I > 0`.
theorem sir_endemic_hasDerivWithinAt_lyapunov (hinc : Incidence h g) {e : ℝ × ℝ} (he1 : 0 < e.1)
    (he2 : 0 < e.2) (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < (x t).1) (hI : 0 < (x t).2) :
    HasDerivWithinAt (fun s => lyapunovIntegral h e.1 (x s).1 + lyapunovIntegral g e.2 (x s).2)
      ((1 - h e.1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
        (1 - g e.2 / g (x t).2) * (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2)) (Ici 0) t := by
  have h1 : HasDerivAt (lyapunovIntegral h e.1) (1 - h e.1 / h (x t).1) (x t).1 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_h_Ioi (fun _ hs => hinc.h_pos hs) he1 hS
  have h2 : HasDerivAt (lyapunovIntegral g e.2) (1 - g e.2 / g (x t).2) (x t).2 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_g_Ioi (fun _ hs => hinc.g_pos hs) he2 hI
  exact (HasDerivAt.comp_hasDerivWithinAt_of_eq t h1 (sir_hasDerivWithinAt_fst hx ht) rfl).add
    (HasDerivAt.comp_hasDerivWithinAt_of_eq t h2 (sir_hasDerivWithinAt_snd hx ht) rfl)

-- At a zero `(S*, I*)` of the field with `S*, I* > 0`, the endemic Lyapunov function is
-- nonincreasing along a solution with `S, I > 0` on `[0, ∞)`.
theorem sir_endemic_lyapunov_antitoneOn (hinc : Incidence h g) (hμ : 0 < μ) {e : ℝ × ℝ}
    (he1 : 0 < e.1) (he2 : 0 < e.2) (he : sirField h g μ δ e = 0)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < (x t).1 ∧ 0 < (x t).2) :
    AntitoneOn (fun t => lyapunovIntegral h e.1 (x t).1 + lyapunovIntegral g e.2 (x t).2)
      (Ici 0) := by
  intro s hs t _ hst
  have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) hs hst
    (fun τ hτ => sir_endemic_hasDerivWithinAt_lyapunov hinc he1 he2 hx hτ (hpos τ hτ).1
      (hpos τ hτ).2) fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      have h1 := sir_endemic_lyapunov_deriv_le hinc he1 he2 he (hpos τ hτ0).1 (hpos τ hτ0).2
      have h2 := mul_nonneg hμ.le (mul_one_sub_div_nonneg (fun _ hs => hinc.h_pos hs)
        hinc.strictMonoOn_h_Ioi he1 (hpos τ hτ0).1)
      linarith
  linarith

-- Along a solution in the closed quadrant with `S(0), I(0) > 0`, both fractions are positive at
-- every time `t ≥ 0`.
theorem sir_pos_of_pos (hinc : Incidence h g) (hμ : 0 < μ)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h01 : 0 < (x 0).1)
    (h02 : 0 < (x 0).2) {t : ℝ} (ht : 0 ≤ t) : 0 < (x t).1 ∧ 0 < (x t).2 := by
  refine ⟨?_, sir_snd_pos hinc hx hD h02 ht⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact h01
  · exact sir_fst_pos hinc hμ hx hD ht

-- A zero `(S*, I*)` of the field with `S*, I* > 0` is Lyapunov stable for the solutions in the
-- closed quadrant.
theorem sir_endemic_lyapunovStable (hinc : Incidence h g) (hμ : 0 < μ) {e : ℝ × ℝ}
    (he1 : 0 < e.1) (he2 : 0 < e.2) (he : sirField h g μ δ e = 0) :
    ∀ ε > 0, ∃ δ' > 0, ∀ x : ℝ → ℝ × ℝ,
      IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) → dist (x 0) e < δ' →
        ∀ t, 0 ≤ t → dist (x t) e < ε := by
  intro ε hε
  have hch := hinc.continuousOn_h_Ioi
  have hph : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hmh := hinc.strictMonoOn_h_Ioi
  have hcg := hinc.continuousOn_g_Ioi
  have hpg : ∀ x, 0 < x → 0 < g x := fun _ hx => hinc.g_pos hx
  have hmg := hinc.strictMonoOn_g_Ioi
  set ε' := min ε (min (e.1 / 2) (e.2 / 2)) with hε'
  have hε'pos : 0 < ε' := lt_min hε (lt_min (half_pos he1) (half_pos he2))
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'1 : ε' ≤ e.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'2 : ε' ≤ e.2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hm1 := lyapunovIntegral_pos hch hph hmh he1 (x := e.1 - ε') (by linarith) (by linarith)
  have hm2 := lyapunovIntegral_pos hch hph hmh he1 (x := e.1 + ε') (by linarith) (by linarith)
  have hm3 := lyapunovIntegral_pos hcg hpg hmg he2 (x := e.2 - ε') (by linarith) (by linarith)
  have hm4 := lyapunovIntegral_pos hcg hpg hmg he2 (x := e.2 + ε') (by linarith) (by linarith)
  set m := min (min (lyapunovIntegral h e.1 (e.1 - ε')) (lyapunovIntegral h e.1 (e.1 + ε')))
    (min (lyapunovIntegral g e.2 (e.2 - ε')) (lyapunovIntegral g e.2 (e.2 + ε'))) with hm
  have hmpos : 0 < m := lt_min (lt_min hm1 hm2) (lt_min hm3 hm4)
  have hm_1 : m ≤ lyapunovIntegral h e.1 (e.1 - ε') := (min_le_left _ _).trans (min_le_left _ _)
  have hm_2 : m ≤ lyapunovIntegral h e.1 (e.1 + ε') := (min_le_left _ _).trans (min_le_right _ _)
  have hm_3 : m ≤ lyapunovIntegral g e.2 (e.2 - ε') := (min_le_right _ _).trans (min_le_left _ _)
  have hm_4 : m ≤ lyapunovIntegral g e.2 (e.2 + ε') := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hch hph he1 he1).continuousAt (m / 2) (half_pos hmpos)
  obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hcg hpg he2 he2).continuousAt (m / 2) (half_pos hmpos)
  refine ⟨min (min δ₁ δ₂) (min (e.1 / 2) (e.2 / 2)),
    lt_min (lt_min hδ₁ hδ₂) (lt_min (half_pos he1) (half_pos he2)), fun x hx hD hx0 t ht => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx0 ⊢
  obtain ⟨hS0, hI0⟩ := max_lt_iff.1 hx0
  have hS0δ : |(x 0).1 - e.1| < δ₁ := hS0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hI0δ : |(x 0).2 - e.2| < δ₂ := hI0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hS0h : |(x 0).1 - e.1| < e.1 / 2 :=
    hS0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hI0h : |(x 0).2 - e.2| < e.2 / 2 :=
    hI0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h01 : 0 < (x 0).1 := by
    have := (abs_lt.1 hS0h).1
    linarith
  have h02 : 0 < (x 0).2 := by
    have := (abs_lt.1 hI0h).1
    linarith
  have hΦ1 : lyapunovIntegral h e.1 (x 0).1 < m / 2 := by
    have := hc1 (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hΦ2 : lyapunovIntegral g e.2 (x 0).2 < m / 2 := by
    have := hc2 (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hpos := fun s (hs : 0 ≤ s) => sir_pos_of_pos hinc hμ hx hD h01 h02 hs
  have hWt : lyapunovIntegral h e.1 (x t).1 + lyapunovIntegral g e.2 (x t).2 ≤
      lyapunovIntegral h e.1 (x 0).1 + lyapunovIntegral g e.2 (x 0).2 :=
    sir_endemic_lyapunov_antitoneOn hinc hμ he1 he2 he hx hpos (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
      ht
  have hΦS := lyapunovIntegral_nonneg hch hph hmh he1 (hpos t ht).1
  have hΦI := lyapunovIntegral_nonneg hcg hpg hmg he2 (hpos t ht).2
  exact max_lt ((abs_sub_lt_of_lyapunovIntegral_lt hch hph hmh he1 hε'pos (by linarith)
    (hpos t ht).1 (by linarith) (by linarith)).trans_le hε'ε)
    ((abs_sub_lt_of_lyapunovIntegral_lt hcg hpg hmg he2 hε'pos (by linarith)
    (hpos t ht).2 (by linarith) (by linarith)).trans_le hε'ε)

-- At a zero `(S*, I*)` of the field with `S*, I* > 0`, every solution in the closed quadrant with
-- `S(0), I(0) > 0` tends to `(S*, I*)`.
theorem sir_endemic_tendsto_of_pos (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    {e : ℝ × ℝ} (he1 : 0 < e.1) (he2 : 0 < e.2) (he : sirField h g μ δ e = 0)
    {x : ℝ → ℝ × ℝ} (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h01 : 0 < (x 0).1)
    (h02 : 0 < (x 0).2) : Tendsto x atTop (𝓝 e) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hch := hinc.continuousOn_h_Ioi
  have hph : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hmh := hinc.strictMonoOn_h_Ioi
  have hcg := hinc.continuousOn_g_Ioi
  have hpg : ∀ x, 0 < x → 0 < g x := fun _ hx => hinc.g_pos hx
  have hmg := hinc.strictMonoOn_g_Ioi
  have e1 : μ - h e.1 * g e.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have hpos := fun s (hs : 0 ≤ s) => sir_pos_of_pos hinc hμ hx hD h01 h02 hs
  -- the Lyapunov function `W = V ∘ x` and its dissipation
  set W : ℝ → ℝ := fun t => lyapunovIntegral h e.1 (x t).1 + lyapunovIntegral g e.2 (x t).2
    with hW
  set W' : ℝ → ℝ := fun t =>
    (1 - h e.1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
      (1 - g e.2 / g (x t).2) * (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2) with hW'
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t := fun t ht =>
    sir_endemic_hasDerivWithinAt_lyapunov hinc he1 he2 hx ht (hpos t ht).1 (hpos t ht).2
  have hWle : ∀ t, 0 ≤ t → W' t ≤ -(μ * (((x t).1 - e.1) * (1 - h e.1 / h (x t).1))) :=
    fun t ht => sir_endemic_lyapunov_deriv_le hinc he1 he2 he (hpos t ht).1 (hpos t ht).2
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht =>
    add_nonneg (lyapunovIntegral_nonneg hch hph hmh he1 (hpos t ht).1)
      (lyapunovIntegral_nonneg hcg hpg hmg he2 (hpos t ht).2)
  -- bounds: `S, I ≤ 1 + max (S(0) + I(0) - 1) 0` (`sir_fst_add_snd_le`), and a bound on `|S'|`
  -- (`abs_susceptible_deriv_le`)
  set S' : ℝ → ℝ := fun t => μ - h (x t).1 * g (x t).2 - μ * (x t).1 with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (x s).1) (S' t) (Ici 0) t := fun t ht =>
    sir_hasDerivWithinAt_fst hx ht
  set B := 1 + max ((x 0).1 + (x 0).2 - 1) 0 with hB
  have hSB : ∀ t, 0 ≤ t → (x t).1 ≤ B := fun t ht => by
    have := sir_fst_add_snd_le hμ hδ hx hD ht
    linarith [(hpos t ht).2]
  have hIB : ∀ t, 0 ≤ t → (x t).2 ≤ B := fun t ht => by
    have := sir_fst_add_snd_le hμ hδ hx hD ht
    linarith [(hpos t ht).1]
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ μ + μ * B + h B * g B := fun t ht =>
    abs_susceptible_deriv_le hinc hμ (hpos t ht).1.le (hSB t ht) (hinc.g_nonneg (hpos t ht).2.le)
      (hinc.g_le (hpos t ht).2.le (hIB t ht))
  -- `S → S*`, and `W` converges, to some `L ≥ 0`
  obtain ⟨hS1, L, hL0, hWL⟩ := tendsto_of_dissipation hph hmh he1 hμ hSw
    (fun t ht => (hpos t ht).1) hSM hWw hW0 hWle
  -- the infective term of `W` tends to `L`
  have hΦ1 : Tendsto (fun t => lyapunovIntegral h e.1 (x t).1) atTop (𝓝 0) := by
    have := ((hasDerivAt_lyapunovIntegral hch hph he1 he1).continuousAt.tendsto).comp hS1
    rwa [lyapunovIntegral_self] at this
  have hΦI : Tendsto (fun t => lyapunovIntegral g e.2 (x t).2) atTop (𝓝 L) := by
    have := hWL.sub hΦ1
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hW]
    ring
  -- `L = 0`: otherwise `I` would eventually stay on one side of `I*`, away from it, and `S'` would
  -- eventually keep one sign, away from `0`, against the bounds `0 < S ≤ B`
  have hL : L = 0 := by
    by_contra hL0'
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL0')
    obtain ⟨η₀, hη₀, hcont⟩ := Metric.continuousAt_iff.1
      (hasDerivAt_lyapunovIntegral hcg hpg he2 he2).continuousAt (L / 2) (half_pos hLpos)
    set η := min η₀ (e.2 / 2) with hη
    have hηpos : 0 < η := lt_min hη₀ (half_pos he2)
    have hηη₀ : η ≤ η₀ := min_le_left _ _
    have hη2 : η ≤ e.2 / 2 := min_le_right _ _
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hΦI.eventually (lt_mem_nhds (half_lt_self hLpos))).and (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hfar : ∀ t, T ≤ t → η ≤ |(x t).2 - e.2| := fun t ht => by
      by_contra hcon
      push Not at hcon
      have := hcont (show dist (x t).2 e.2 < η₀ by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
      have := (le_abs_self _).trans_lt this
      linarith [(hT t ht).1]
    have hside : (∀ t, T ≤ t → e.2 + η ≤ (x t).2) ∨ (∀ t, T ≤ t → (x t).2 ≤ e.2 - η) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hcon
      have h₁' : (x t₁).2 ≤ e.2 - η := by
        rcases le_abs'.1 (hfar t₁ ht₁) with h | h <;> linarith
      have h₂' : e.2 + η ≤ (x t₂).2 := by
        rcases le_abs'.1 (hfar t₂ ht₂) with h | h <;> linarith
      have hsub : uIcc t₁ t₂ ⊆ Ici T := fun r hr => by
        rcases mem_uIcc.1 hr with h | h
        exacts [mem_Ici.2 (ht₁.trans h.1), mem_Ici.2 (ht₂.trans h.1)]
      have hcontI : ContinuousOn (fun t => (x t).2) (uIcc t₁ t₂) := fun r hr =>
        ((sir_hasDerivWithinAt_snd hx (hT0.trans (hsub hr))).continuousWithinAt).mono
          fun u hu => mem_Ici.2 (hT0.trans (hsub hu))
      obtain ⟨s, hs, hsI⟩ := intermediate_value_uIcc hcontI
        (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩) :
          e.2 ∈ uIcc (x t₁).2 (x t₂).2)
      have hsI' : (x s).2 = e.2 := hsI
      have := hfar s (hsub hs)
      rw [hsI', sub_self, abs_zero] at this
      linarith
    have hh := ((hinc.continuousAt_h he1).tendsto).comp hS1
    have hhe := hinc.h_pos he1
    rcases hside with hup | hdown
    · -- `S' ≤ μ - h(S) g(I* + η) - μ S`, which tends to `-h(S*) (g(I* + η) - g(I*)) < 0`
      have hgg : g e.2 < g (e.2 + η) :=
        hinc.strictMonoOn_g (mem_Ici.2 he2.le) (mem_Ici.2 (by linarith)) (by linarith)
      have hq : Tendsto (fun t => μ - h (x t).1 * g (e.2 + η) - μ * (x t).1) atTop
          (𝓝 (μ - h e.1 * g (e.2 + η) - μ * e.1)) :=
        (tendsto_const_nhds.sub (hh.mul_const _)).sub (hS1.const_mul μ)
      set c := h e.1 * (g (e.2 + η) - g e.2) / 2 with hc
      have hcpos : 0 < c := half_pos (mul_pos hhe (sub_pos.2 hgg))
      have hlt : μ - h e.1 * g (e.2 + η) - μ * e.1 < -c := by
        rw [hc]
        nlinarith [mul_pos hhe (sub_pos.2 hgg)]
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
        ((hq.eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop T))
      have hT₁0 : 0 ≤ T₁ := hT0.trans (hT₁ T₁ le_rfl).2
      have hev := eventually_le_of_deriv_le (f := fun t => (x t).1) (f' := S') (t₀ := T₁)
        (L := -1) hcpos
        (fun t ht => (hSw t (hT₁0.trans ht.le)).hasDerivAt (Ici_mem_nhds (hT₁0.trans_lt ht)))
        fun t ht _ => by
          have h1 := (hT₁ t ht.le).1
          have h3 : g (e.2 + η) ≤ g (x t).2 := hinc.g_le (by linarith) (hup t (hT₁ t ht.le).2)
          have h5 := mul_le_mul_of_nonneg_left h3 (hinc.h_nonneg (hpos t (hT₁0.trans ht.le)).1.le)
          simp only [hS']
          linarith
      obtain ⟨t, ht⟩ := (hev.and (eventually_ge_atTop 0)).exists
      linarith [(hpos t ht.2).1, ht.1]
    · -- `S' ≥ μ - h(S) g(I* - η) - μ S`, which tends to `h(S*) (g(I*) - g(I* - η)) > 0`
      have hgg : g (e.2 - η) < g e.2 :=
        hinc.strictMonoOn_g (mem_Ici.2 (by linarith)) (mem_Ici.2 he2.le) (by linarith)
      have hq : Tendsto (fun t => μ - h (x t).1 * g (e.2 - η) - μ * (x t).1) atTop
          (𝓝 (μ - h e.1 * g (e.2 - η) - μ * e.1)) :=
        (tendsto_const_nhds.sub (hh.mul_const _)).sub (hS1.const_mul μ)
      set c := h e.1 * (g e.2 - g (e.2 - η)) / 2 with hc
      have hcpos : 0 < c := half_pos (mul_pos hhe (sub_pos.2 hgg))
      have hlt : c < μ - h e.1 * g (e.2 - η) - μ * e.1 := by
        rw [hc]
        nlinarith [mul_pos hhe (sub_pos.2 hgg)]
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
        ((hq.eventually (lt_mem_nhds hlt)).and (eventually_ge_atTop T))
      have hT₁0 : 0 ≤ T₁ := hT0.trans (hT₁ T₁ le_rfl).2
      have hev := eventually_ge_of_deriv_ge (f := fun t => (x t).1) (f' := S') (t₀ := T₁)
        (L := B + 1) hcpos
        (fun t ht => (hSw t (hT₁0.trans ht.le)).hasDerivAt (Ici_mem_nhds (hT₁0.trans_lt ht)))
        fun t ht _ => by
          have h1 := (hT₁ t ht.le).1
          have h3 : g (x t).2 ≤ g (e.2 - η) :=
            hinc.g_le (hpos t (hT₁0.trans ht.le)).2.le (hdown t (hT₁ t ht.le).2)
          have h5 := mul_le_mul_of_nonneg_left h3 (hinc.h_nonneg (hpos t (hT₁0.trans ht.le)).1.le)
          simp only [hS']
          linarith
      obtain ⟨t, ht⟩ := (hev.and (eventually_ge_atTop 0)).exists
      linarith [hSB t ht.2, ht.1]
  -- so the infective term of `W` tends to `0`, and `I → I*`
  have hΦI0 : Tendsto (fun t => lyapunovIntegral g e.2 (x t).2) atTop (𝓝 0) := by
    rw [hL] at hΦI
    exact hΦI
  have hI1 : Tendsto (fun t => (x t).2) atTop (𝓝 e.2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' := min ε (e.2 / 2) with hε'
    have hε'pos : 0 < ε' := lt_min hε (half_pos he2)
    have hε'2 : ε' ≤ e.2 / 2 := min_le_right _ _
    have hm3 := lyapunovIntegral_pos hcg hpg hmg he2 (x := e.2 - ε') (by linarith) (by linarith)
    have hm4 := lyapunovIntegral_pos hcg hpg hmg he2 (x := e.2 + ε') (by linarith) (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hΦI0.eventually (gt_mem_nhds (lt_min hm3 hm4))).and (eventually_ge_atTop 0))
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_lt_of_lyapunovIntegral_lt hcg hpg hmg he2 hε'pos (by linarith)
      (hpos t (hT t ht).2).2 ((hT t ht).1.trans_le (min_le_left _ _))
      ((hT t ht).1.trans_le (min_le_right _ _))).trans_le (min_le_left _ _)
  exact hS1.prodMk_nhds hI1

-- At a zero `(S*, I*)` of the field with `S*, I* > 0`, every solution in the closed quadrant with
-- `I(0) > 0` tends to `(S*, I*)`: from time `1` on, both fractions are positive.
theorem sir_endemic_tendsto (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) {e : ℝ × ℝ}
    (he1 : 0 < e.1) (he2 : 0 < e.2) (he : sirField h g μ δ e = 0) {x : ℝ → ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h02 : 0 < (x 0).2) :
    Tendsto x atTop (𝓝 e) := by
  have hyc : IsIntegralCurveOn (fun t => x (t + 1)) (fun _ => sirField h g μ δ) (Ici 0) :=
    (hx.comp_add 1).mono fun t ht => by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
      exact mem_Ici.2 (by linarith [mem_Ici.1 ht])
  have hy1 : 0 < (x (0 + 1)).1 := by
    rw [zero_add]
    exact sir_fst_pos hinc hμ hx hD one_pos
  have hy2 : 0 < (x (0 + 1)).2 := by
    rw [zero_add]
    exact sir_snd_pos hinc hx hD h02 zero_le_one
  have hlim := sir_endemic_tendsto_of_pos hinc hμ hδ he1 he2 he hyc
    (fun t ht => hD (t + 1) (by linarith)) hy1 hy2
  exact (tendsto_map'_iff.2 hlim).mono_left (map_add_atTop_eq (1 : ℝ)).ge

end Curve

end SIR

/-! ### The SEIR model

The comments in this section assume the standing hypotheses `Incidence h g`, `μ > 0`, `δ ≥ 0` and
`θ > 0`; each lemma takes those it uses as arguments. -/

section SEIR

variable {h g : ℝ → ℝ} {μ δ θ : ℝ}

-- When `R₀ ≤ 1`, `(1, 0, 0)` is the only zero of the SEIR field in the closed nonnegative orthant.
theorem seir_eq_of_field_eq_zero (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) {e : ℝ × ℝ × ℝ} (h1 : 0 ≤ e.1) (h3 : 0 ≤ e.2.2)
    (he : seirField h g μ δ θ e = 0) : e = (1, 0, 0) := by
  have hf1 : μ - h e.1 * g e.2.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have hf2 : h e.1 * g e.2.2 - (θ + μ) * e.2.1 = 0 := congrArg (fun p => p.2.1) he
  have hf3 : θ * e.2.1 - (δ + μ) * e.2.2 = 0 := congrArg (fun p => p.2.2) he
  have hδμ : 0 < δ + μ := by linarith
  have hB : 0 < (θ + μ) / θ * (δ + μ) := mul_pos (div_pos (by linarith) hθ) hδμ
  have hBθ : (θ + μ) / θ * θ = θ + μ := div_mul_cancel₀ _ hθ.ne'
  have hR : h 1 * slopeAtZero g ≤ (θ + μ) / θ * (δ + μ) := by
    unfold seirR0 at hR0
    rwa [div_le_one hB] at hR0
  have hI : e.2.2 = 0 := by
    by_contra hne
    have hIpos : 0 < e.2.2 := lt_of_le_of_ne h3 (Ne.symm hne)
    -- `h(S) g(I) = (θ + μ) E = B (δ + μ) I` with `B = (θ + μ) / θ`
    have hBI : h e.1 * g e.2.2 = (θ + μ) / θ * (δ + μ) * e.2.2 := by
      linear_combination hf2 + (θ + μ) / θ * hf3 - e.2.1 * hBθ
    have hS1 : e.1 < 1 := by
      have : 0 < μ * (1 - e.1) := by
        have : μ * (1 - e.1) = (θ + μ) / θ * (δ + μ) * e.2.2 := by linarith
        rw [this]
        exact mul_pos hB hIpos
      by_contra hcon
      push Not at hcon
      nlinarith
    have hh : h e.1 < h 1 := hinc.strictMonoOn_h (mem_Ici.2 h1) (mem_Ici.2 zero_le_one) hS1
    have hg := hinc.g_pos hIpos
    have hgle := hinc.g_le_slopeAtZero_mul h3
    have h1pos : 0 < h 1 := hinc.h_pos one_pos
    have e1 : h e.1 * g e.2.2 < h 1 * g e.2.2 := mul_lt_mul_of_pos_right hh hg
    have e2 : h 1 * g e.2.2 ≤ h 1 * (slopeAtZero g * e.2.2) :=
      mul_le_mul_of_nonneg_left hgle h1pos.le
    have e3 : h 1 * (slopeAtZero g * e.2.2) ≤ (θ + μ) / θ * (δ + μ) * e.2.2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR h3
    linarith
  have hE : e.2.1 = 0 := by
    rw [hI, mul_zero, sub_zero] at hf3
    exact (mul_eq_zero.1 hf3).resolve_left hθ.ne'
  have hS : e.1 = 1 := by
    rw [hI, hinc.g_zero, mul_zero, sub_zero] at hf1
    have : μ * (1 - e.1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hμ.ne'
    linarith
  exact Prod.ext hS (Prod.ext hE hI)

-- When `R₀ ≤ 1`, the derivative of the Lyapunov function `V(S, E, I) = Φ(S) + E + B I`,
-- `B = (θ + μ) / θ`, along the field at `(S, E, I)` with `S > 0` and `I ≥ 0` is at most
-- `-μ (S - 1) (1 - h(1) / h(S))`.
theorem seir_lyapunov_deriv_le (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) {S E I : ℝ} (hS : 0 < S) (hI : 0 ≤ I) :
    (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (θ + μ) * E) +
        (θ + μ) / θ * (θ * E - (δ + μ) * I) ≤ -(μ * ((S - 1) * (1 - h 1 / h S))) := by
  have hB : 0 < (θ + μ) / θ * (δ + μ) := mul_pos (div_pos (by linarith) hθ) (by linarith)
  have hR : h 1 * slopeAtZero g ≤ (θ + μ) / θ * (δ + μ) := by
    unfold seirR0 at hR0
    rwa [div_le_one hB] at hR0
  have h1pos := hinc.h_pos one_pos
  have hcancel : h 1 / h S * h S = h 1 := div_mul_cancel₀ _ (hinc.h_pos hS).ne'
  have hBθ : (θ + μ) / θ * θ = θ + μ := div_mul_cancel₀ _ hθ.ne'
  have key : (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (θ + μ) * E) +
        (θ + μ) / θ * (θ * E - (δ + μ) * I) =
      -(μ * ((S - 1) * (1 - h 1 / h S))) + (h 1 * g I - (θ + μ) / θ * (δ + μ) * I) := by
    linear_combination (g I) * hcancel + E * hBθ
  have hgI : h 1 * g I ≤ (θ + μ) / θ * (δ + μ) * I :=
    calc h 1 * g I ≤ h 1 * (slopeAtZero g * I) :=
          mul_le_mul_of_nonneg_left (hinc.g_le_slopeAtZero_mul hI) h1pos.le
      _ = h 1 * slopeAtZero g * I := by ring
      _ ≤ (θ + μ) / θ * (δ + μ) * I := mul_le_mul_of_nonneg_right hR hI
  linarith

-- When `R₀ > 1`, the field has exactly one zero with `S, E ≥ 0` and `I > 0`, and its coordinates
-- are positive. At a zero, `E = (δ + μ) I / θ`, so `(S, I)` is a zero of the SIR field with
-- `δ + μ` replaced by `B (δ + μ)`, whose reproduction number is `R₀` (`sir_exists_endemic`).
theorem seir_exists_endemic (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : 1 < seirR0 h g μ δ θ) :
    ∃ e : ℝ × ℝ × ℝ, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2 ∧ seirField h g μ δ θ e = 0 ∧
      ∀ e' : ℝ × ℝ × ℝ, 0 ≤ e'.1 → 0 ≤ e'.2.1 → 0 < e'.2.2 → seirField h g μ δ θ e' = 0 →
        e' = e := by
  have hB1 : 1 ≤ (θ + μ) / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hκ : δ + μ ≤ (θ + μ) / θ * (δ + μ) := le_mul_of_one_le_left (by linarith) hB1
  have hBθ : (θ + μ) / θ * θ = θ + μ := div_mul_cancel₀ _ hθ.ne'
  have hR0' : sirR0 h g μ ((θ + μ) / θ * (δ + μ) - μ) = seirR0 h g μ δ θ := by
    simp only [sirR0, seirR0, sub_add_cancel]
  obtain ⟨p, hp1, hp2, hp, huniq⟩ := sir_exists_endemic (δ := (θ + μ) / θ * (δ + μ) - μ) hinc hμ
    (by linarith) (hR0' ▸ hR0)
  have f1 : μ - h p.1 * g p.2 - μ * p.1 = 0 := congrArg Prod.fst hp
  have f2 : h p.1 * g p.2 - ((θ + μ) / θ * (δ + μ) - μ + μ) * p.2 = 0 := congrArg Prod.snd hp
  refine ⟨(p.1, (δ + μ) / θ * p.2, p.2), hp1, mul_pos (div_pos (by linarith) hθ) hp2, hp2,
    Prod.ext f1 (Prod.ext ?_ ?_), fun e' h1 h2 h3 he' => ?_⟩
  · change h p.1 * g p.2 - (θ + μ) * ((δ + μ) / θ * p.2) = 0
    linear_combination f2
  · change θ * ((δ + μ) / θ * p.2) - (δ + μ) * p.2 = 0
    rw [← mul_assoc, mul_div_cancel₀ _ hθ.ne', sub_self]
  · have g1 : μ - h e'.1 * g e'.2.2 - μ * e'.1 = 0 := congrArg Prod.fst he'
    have g2 : h e'.1 * g e'.2.2 - (θ + μ) * e'.2.1 = 0 := congrArg (fun q => q.2.1) he'
    have g3 : θ * e'.2.1 - (δ + μ) * e'.2.2 = 0 := congrArg (fun q => q.2.2) he'
    obtain ⟨hq1, hq2⟩ := Prod.ext_iff.1 (huniq (e'.1, e'.2.2) h1 h3 (Prod.ext g1 (by
      change h e'.1 * g e'.2.2 - ((θ + μ) / θ * (δ + μ) - μ + μ) * e'.2.2 = 0
      linear_combination g2 + (θ + μ) / θ * g3 - e'.2.1 * hBθ)))
    simp only at hq1 hq2
    have hE : e'.2.1 = (δ + μ) / θ * e'.2.2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hθ.ne']
      linear_combination g3
    refine Prod.ext hq1 (Prod.ext ?_ hq2)
    change e'.2.1 = (δ + μ) / θ * p.2
    rw [hE, hq2]

-- At a zero `(S*, E*, I*)` of the field with positive coordinates, the derivative of the endemic
-- Lyapunov function `Φ_h(S) + Φ_id(E) + B Φ_g(I)`, where `Φ_φ(y) = ∫_{y*}^y (1 - φ(y*) / φ)`, along
-- the field at `(S, E, I)` with `S, E, I > 0` is at most `-μ (S - S*) (1 - h(S*) / h(S))`: the rest
-- is `-h(S*) g(I*)` times `p + q + r - 3 + (g(I*) - g(I)) (g(I) I* - g(I*) I) / (g(I) g(I*) I*)`,
-- with `p = h(S*) / h(S)`, `q = h(S) g(I) E* / (h(S*) g(I*) E)` and `r = g(I*) E / (g(I) E*)`,
-- and `p + q + r ≥ 3` since `p q r = 1`.
theorem seir_endemic_lyapunov_deriv_le (hinc : Incidence h g) (hθ : 0 < θ) {e : ℝ × ℝ × ℝ}
    (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2) (he : seirField h g μ δ θ e = 0)
    {S E I : ℝ} (hS : 0 < S) (hE : 0 < E) (hI : 0 < I) :
    (1 - h e.1 / h S) * (μ - h S * g I - μ * S) + (1 - e.2.1 / E) * (h S * g I - (θ + μ) * E) +
        (θ + μ) / θ * ((1 - g e.2.2 / g I) * (θ * E - (δ + μ) * I)) ≤
      -(μ * ((S - e.1) * (1 - h e.1 / h S))) := by
  have e1 : μ - h e.1 * g e.2.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have e2 : h e.1 * g e.2.2 - (θ + μ) * e.2.1 = 0 := congrArg (fun q => q.2.1) he
  have e3 : θ * e.2.1 - (δ + μ) * e.2.2 = 0 := congrArg (fun q => q.2.2) he
  have ha := hinc.h_pos hS
  have ha' := hinc.h_pos he1
  have hb := hinc.g_pos hI
  have hb' := hinc.g_pos he3
  have hθμ : θ + μ = h e.1 * g e.2.2 / e.2.1 := by
    rw [eq_div_iff he2.ne']
    linarith
  have hδμ : δ + μ = θ * e.2.1 / e.2.2 := by
    rw [eq_div_iff he3.ne']
    linarith
  have step1 : (1 - h e.1 / h S) * (μ - h S * g I - μ * S) +
        (1 - e.2.1 / E) * (h S * g I - (θ + μ) * E) +
        (θ + μ) / θ * ((1 - g e.2.2 / g I) * (θ * E - (δ + μ) * I)) +
        μ * ((S - e.1) * (1 - h e.1 / h S)) =
      (1 - h e.1 / h S) * (h e.1 * g e.2.2 - h S * g I) +
        (1 - e.2.1 / E) * (h S * g I - (θ + μ) * E) +
        (θ + μ) / θ * ((1 - g e.2.2 / g I) * (θ * E - (δ + μ) * I)) := by
    linear_combination (1 - h e.1 / h S) * e1
  have step2 : (1 - h e.1 / h S) * (h e.1 * g e.2.2 - h S * g I) +
        (1 - e.2.1 / E) * (h S * g I - h e.1 * g e.2.2 / e.2.1 * E) +
        h e.1 * g e.2.2 / e.2.1 / θ *
          ((1 - g e.2.2 / g I) * (θ * E - θ * e.2.1 / e.2.2 * I)) =
      -(h e.1 * g e.2.2) * (h e.1 / h S + h S * g I * e.2.1 / (h e.1 * g e.2.2 * E) +
        g e.2.2 * E / (g I * e.2.1) - 3 +
        (g e.2.2 - g I) * (g I * e.2.2 - g e.2.2 * I) / (g I * g e.2.2 * e.2.2)) := by
    field_simp
    ring
  have hpqr : 3 ≤ h e.1 / h S + h S * g I * e.2.1 / (h e.1 * g e.2.2 * E) +
      g e.2.2 * E / (g I * e.2.1) :=
    MathlibExt.Biology.Epidemiology.SEIRVital.three_le_add_of_mul_eq_one (by positivity)
      (by positivity) (by positivity) (by field_simp)
  have hY : 0 ≤ (g e.2.2 - g I) * (g I * e.2.2 - g e.2.2 * I) / (g I * g e.2.2 * e.2.2) :=
    div_nonneg (hinc.g_cross_nonneg hI he3) (by positivity)
  have hK := mul_nonneg (mul_pos ha' hb').le (add_nonneg (sub_nonneg.2 hpqr) hY)
  rw [hθμ, hδμ] at step1 ⊢
  linarith

section Curve

variable {x : ℝ → ℝ × ℝ × ℝ}

theorem seir_hasDerivWithinAt_fst
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).1) (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) (Ici 0) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))

theorem seir_hasDerivWithinAt_snd
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).2.1) (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1)
      (Ici 0) t := by
  have h2 : HasDerivWithinAt (fun s => (x s).2)
      (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1, θ * (x t).2.1 - (δ + μ) * (x t).2.2)
      (Ici 0) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivWithinAt t h2

theorem seir_hasDerivWithinAt_thd
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).2.2) (θ * (x t).2.1 - (δ + μ) * (x t).2.2) (Ici 0) t := by
  have h2 : HasDerivWithinAt (fun s => (x s).2)
      (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1, θ * (x t).2.1 - (δ + μ) * (x t).2.2)
      (Ici 0) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))
  exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivWithinAt t h2

-- Along a solution in the closed orthant, the susceptible fraction is positive at every `t > 0`.
theorem seir_fst_pos (hinc : Incidence h g) (hμ : 0 < μ)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}) {t : ℝ}
    (ht : 0 < t) : 0 < (x t).1 :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
    (fun s hs => (hD s hs).1) ((seir_hasDerivWithinAt_fst hx ht.le).hasDerivAt (Ici_mem_nhds ht))
    ht fun h0 => by rw [h0, hinc.h_zero]; simpa using hμ

-- The Lyapunov function `V(S, E, I) = Φ(S) + E + B I`, `B = (θ + μ) / θ`, along a solution, at a
-- time with `S > 0`.
theorem seir_hasDerivWithinAt_lyapunov (hinc : Incidence h g)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (x t).1) :
    HasDerivWithinAt
      (fun s => lyapunovIntegral h 1 (x s).1 + (x s).2.1 + (θ + μ) / θ * (x s).2.2)
      ((1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) +
        (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1) +
        (θ + μ) / θ * (θ * (x t).2.1 - (δ + μ) * (x t).2.2)) (Ici 0) t := by
  have h1 : HasDerivAt (lyapunovIntegral h 1) (1 - h 1 / h (x t).1) (x t).1 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_h_Ioi (fun _ hs => hinc.h_pos hs) one_pos hS
  exact ((HasDerivAt.comp_hasDerivWithinAt_of_eq t h1 (seir_hasDerivWithinAt_fst hx ht) rfl).add
    (seir_hasDerivWithinAt_snd hx ht)).add ((seir_hasDerivWithinAt_thd hx ht).const_mul _)

-- When `R₀ ≤ 1`, the Lyapunov function is nonincreasing along a solution in the closed orthant
-- with `S(0) > 0`.
theorem seir_lyapunov_antitoneOn (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).1) :
    AntitoneOn (fun t => lyapunovIntegral h 1 (x t).1 + (x t).2.1 + (θ + μ) / θ * (x t).2.2)
      (Ici 0) := by
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact seir_fst_pos hinc hμ hx hD ht
  intro s hs t _ hst
  have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) hs hst
    (fun τ hτ => seir_hasDerivWithinAt_lyapunov hinc hx hτ (hS τ hτ)) fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      have h1 := seir_lyapunov_deriv_le hinc hμ hδ hθ hR0 (E := (x τ).2.1) (hS τ hτ0)
        (hD τ hτ0).2.2
      have h2 := mul_nonneg hμ.le (mul_one_sub_div_nonneg (fun _ hs => hinc.h_pos hs)
        hinc.strictMonoOn_h_Ioi one_pos (hS τ hτ0))
      linarith
  linarith

-- When `R₀ ≤ 1`, `(1, 0, 0)` is Lyapunov stable for the solutions in the closed orthant.
theorem seir_lyapunovStable (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) :
    ∀ ε > 0, ∃ δ' > 0, ∀ x : ℝ → ℝ × ℝ × ℝ,
      IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}) →
      dist (x 0) (1, 0, 0) < δ' → ∀ t, 0 ≤ t → dist (x t) (1, 0, 0) < ε := by
  intro ε hε
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  have hB1 : 1 ≤ (θ + μ) / θ := by rw [le_div_iff₀ hθ]; linarith
  set ε' := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hm1 := lyapunovIntegral_pos hc hp hm one_pos (x := 1 - ε') (by linarith) (by linarith)
  have hm2 := lyapunovIntegral_pos hc hp hm one_pos (x := 1 + ε') (by linarith) (by linarith)
  set m := min ε' (min (lyapunovIntegral h 1 (1 - ε')) (lyapunovIntegral h 1 (1 + ε'))) with hmdef
  have hmpos : 0 < m := lt_min hε'pos (lt_min hm1 hm2)
  have hm_le : m ≤ ε' := min_le_left _ _
  have hm_le1 : m ≤ lyapunovIntegral h 1 (1 - ε') := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le2 : m ≤ lyapunovIntegral h 1 (1 + ε') := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt (m / 2) (half_pos hmpos)
  have hBpos : 0 < (θ + μ) / θ := by linarith
  set η := m / (4 * ((θ + μ) / θ)) with hη
  have hηpos : 0 < η := div_pos hmpos (by linarith)
  have hBη : (θ + μ) / θ * η = m / 4 := by
    rw [hη]
    field_simp
  refine ⟨min δ₁ (min η (1 / 2)), lt_min hδ₁ (lt_min hηpos (by norm_num)),
    fun x hx hD hx0 t ht => ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hx0 ⊢
  obtain ⟨hS0, hEI0⟩ := max_lt_iff.1 hx0
  obtain ⟨hE0, hI0⟩ := max_lt_iff.1 hEI0
  have hS0δ : |(x 0).1 - 1| < δ₁ := hS0.trans_le (min_le_left _ _)
  have hS0h : |(x 0).1 - 1| < 1 / 2 :=
    hS0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hE0η : (x 0).2.1 < η := by
    have := hE0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hI0η : (x 0).2.2 < η := by
    have := hI0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have h0 : 0 < (x 0).1 := by
    have := (abs_lt.1 hS0h).1
    linarith
  have hΦ0 : lyapunovIntegral h 1 (x 0).1 < m / 2 := by
    have := hcont (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hEI : (x 0).2.1 + (θ + μ) / θ * (x 0).2.2 < m / 2 := by
    have h3 : (θ + μ) / θ * (x 0).2.2 < (θ + μ) / θ * η := mul_lt_mul_of_pos_left hI0η hBpos
    have h4 : η ≤ (θ + μ) / θ * η := le_mul_of_one_le_left hηpos.le hB1
    linarith
  have hS : 0 < (x t).1 := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact seir_fst_pos hinc hμ hx hD ht
  have hEt : 0 ≤ (x t).2.1 := (hD t ht).2.1
  have hIt : 0 ≤ (x t).2.2 := (hD t ht).2.2
  have hWt : lyapunovIntegral h 1 (x t).1 + (x t).2.1 + (θ + μ) / θ * (x t).2.2 ≤
      lyapunovIntegral h 1 (x 0).1 + (x 0).2.1 + (θ + μ) / θ * (x 0).2.2 :=
    seir_lyapunov_antitoneOn hinc hμ hδ hθ hR0 hx hD h0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hΦt := lyapunovIntegral_nonneg hc hp hm one_pos hS
  have hBI : (x t).2.2 ≤ (θ + μ) / θ * (x t).2.2 := le_mul_of_one_le_left hIt hB1
  refine max_lt ((abs_sub_lt_of_lyapunovIntegral_lt hc hp hm one_pos hε'pos (by linarith) hS
    (by linarith) (by linarith)).trans_le hε'ε) (max_lt ?_ ?_)
  · rw [sub_zero, abs_of_nonneg hEt]
    linarith
  · rw [sub_zero, abs_of_nonneg hIt]
    linarith

-- When `R₀ ≤ 1`, every solution in the closed orthant with `S(0) > 0` tends to `(1, 0, 0)`.
theorem seir_tendsto_of_fst_pos (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).1) : Tendsto x atTop (𝓝 (1, 0, 0)) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  have h1pos : 0 < h 1 := hinc.h_pos one_pos
  have hB1 : 1 ≤ (θ + μ) / θ := by rw [le_div_iff₀ hθ]; linarith
  have hBθ : θ * ((θ + μ) / θ) = θ + μ := mul_div_cancel₀ _ hθ.ne'
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact seir_fst_pos hinc hμ hx hD ht
  have hE : ∀ t, 0 ≤ t → 0 ≤ (x t).2.1 := fun t ht => (hD t ht).2.1
  have hI : ∀ t, 0 ≤ t → 0 ≤ (x t).2.2 := fun t ht => (hD t ht).2.2
  -- the Lyapunov function `W = V ∘ x` and its dissipation
  set W : ℝ → ℝ := fun t => lyapunovIntegral h 1 (x t).1 + (x t).2.1 + (θ + μ) / θ * (x t).2.2
    with hW
  set W' : ℝ → ℝ := fun t =>
    (1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) +
      (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1) +
      (θ + μ) / θ * (θ * (x t).2.1 - (δ + μ) * (x t).2.2) with hW'
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t := fun t ht =>
    seir_hasDerivWithinAt_lyapunov hinc hx ht (hS t ht)
  have hWle : ∀ t, 0 ≤ t → W' t ≤ -(μ * (((x t).1 - 1) * (1 - h 1 / h (x t).1))) := fun t ht =>
    seir_lyapunov_deriv_le hinc hμ hδ hθ hR0 (hS t ht) (hI t ht)
  have hBI : ∀ t, 0 ≤ t → (x t).2.2 ≤ (θ + μ) / θ * (x t).2.2 := fun t ht =>
    le_mul_of_one_le_left (hI t ht) hB1
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht => by
    have := lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)
    have := hBI t ht
    simp only [hW]
    linarith [hE t ht, hI t ht]
  have hanti : AntitoneOn W (Ici 0) := seir_lyapunov_antitoneOn hinc hμ hδ hθ hR0 hx hD h0
  -- bounds: `S ≤ 1 + max (S(0) - 1) 0` (`susceptible_le`), `I ≤ W(0)`, and a bound on `|S'|`
  -- (`abs_susceptible_deriv_le`)
  set S' : ℝ → ℝ := fun t => μ - h (x t).1 * g (x t).2.2 - μ * (x t).1 with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (x s).1) (S' t) (Ici 0) t := fun t ht =>
    seir_hasDerivWithinAt_fst hx ht
  have hSB : ∀ t, 0 ≤ t → (x t).1 ≤ 1 + max ((x 0).1 - 1) 0 := fun t ht =>
    susceptible_le (G := fun s => g (x s).2.2) hinc hμ hSw (fun s hs => (hS s hs).le)
      (fun s hs => hinc.g_nonneg (hI s hs)) ht
  have hIle : ∀ t, 0 ≤ t → (x t).2.2 ≤ W 0 := fun t ht => by
    have h1 : W t ≤ W 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 := lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)
    simp only [hW] at h1
    linarith [hE t ht, hBI t ht]
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ μ + μ * (1 + max ((x 0).1 - 1) 0) +
      h (1 + max ((x 0).1 - 1) 0) * g (W 0) := fun t ht =>
    abs_susceptible_deriv_le hinc hμ (hS t ht).le (hSB t ht) (hinc.g_nonneg (hI t ht))
      (hinc.g_le (hI t ht) (hIle t ht))
  -- the susceptible fraction tends to `1`, and `W` converges, to some `L ≥ 0`
  obtain ⟨hS1, L, hL0, hWL⟩ := tendsto_of_dissipation hp hm one_pos hμ hSw hS hSM hWw hW0 hWle
  -- so `Q = E + B I` tends to `L`
  have hΦ1 : Tendsto (fun t => lyapunovIntegral h 1 (x t).1) atTop (𝓝 0) := by
    have := ((hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt.tendsto).comp hS1
    rwa [lyapunovIntegral_self] at this
  set Q : ℝ → ℝ := fun t => (x t).2.1 + (θ + μ) / θ * (x t).2.2 with hQ
  have hQL : Tendsto Q atTop (𝓝 L) := by
    have := hWL.sub hΦ1
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hW, hQ]
    ring
  -- `L = 0`: otherwise `I' = θ Q - (θ + δ + 2 μ) I` keeps `I` eventually above some `η > 0`, and
  -- then `S'` would tend to at most `-h(1) g(η) < 0`
  have hL : L = 0 := by
    by_contra hL0'
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL0')
    have hκ : 0 < θ + δ + 2 * μ := by linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hQL.eventually (lt_mem_nhds (half_lt_self hLpos))).and (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    set η := θ * L / (4 * (θ + δ + 2 * μ)) with hη
    have hηpos : 0 < η := div_pos (mul_pos hθ hLpos) (by linarith)
    have hκη : (θ + δ + 2 * μ) * η = θ * L / 4 := by
      rw [hη]
      field_simp
    have hIev := eventually_ge_of_deriv_ge (f := fun t => (x t).2.2)
      (f' := fun t => θ * (x t).2.1 - (δ + μ) * (x t).2.2) (t₀ := T) (L := η) (c := θ * L / 4)
      (div_pos (mul_pos hθ hLpos) four_pos)
      (fun t ht => (seir_hasDerivWithinAt_thd hx (hT0.trans ht.le)).hasDerivAt
        (Ici_mem_nhds (hT0.trans_lt ht)))
      fun t ht hIt => by
        change θ * L / 4 ≤ θ * (x t).2.1 - (δ + μ) * (x t).2.2
        have hQt : L / 2 < Q t := (hT t ht.le).1
        have hrw : θ * (x t).2.1 - (δ + μ) * (x t).2.2 =
            θ * Q t - (θ + δ + 2 * μ) * (x t).2.2 := by
          simp only [hQ]
          linear_combination (-(x t).2.2) * hBθ
        have h1 : θ * (L / 2) < θ * Q t := mul_lt_mul_of_pos_left hQt hθ
        have h2 : (θ + δ + 2 * μ) * (x t).2.2 ≤ (θ + δ + 2 * μ) * η :=
          mul_le_mul_of_nonneg_left hIt hκ.le
        rw [hrw]
        linarith
    have hgη := hinc.g_pos hηpos
    have hq : Tendsto (fun t => μ - h (x t).1 * g η - μ * (x t).1) atTop
        (𝓝 (μ - h 1 * g η - μ * 1)) :=
      (tendsto_const_nhds.sub ((((hinc.continuousAt_h one_pos).tendsto).comp hS1).mul_const _)).sub
        (hS1.const_mul μ)
    set c := h 1 * g η / 2 with hc
    have hcpos : 0 < c := half_pos (mul_pos h1pos hgη)
    have hlt : μ - h 1 * g η - μ * 1 < -c := by
      rw [hc]
      nlinarith [mul_pos h1pos hgη]
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
      (((hq.eventually (gt_mem_nhds hlt)).and hIev).and (eventually_ge_atTop T))
    have hT₁0 : 0 ≤ T₁ := hT0.trans (hT₁ T₁ le_rfl).2
    have hev := eventually_le_of_deriv_le (f := fun t => (x t).1) (f' := S') (t₀ := T₁)
      (L := -1) hcpos
      (fun t ht => (hSw t (hT₁0.trans ht.le)).hasDerivAt (Ici_mem_nhds (hT₁0.trans_lt ht)))
      fun t ht _ => by
        have h1 := (hT₁ t ht.le).1.1
        have h2 : η ≤ (x t).2.2 := (hT₁ t ht.le).1.2
        have h3 : g η ≤ g (x t).2.2 := hinc.g_le hηpos.le h2
        have h5 := mul_le_mul_of_nonneg_left h3 (hinc.h_nonneg (hS t (hT₁0.trans ht.le)).le)
        simp only [hS']
        linarith
    obtain ⟨t, ht⟩ := (hev.and (eventually_ge_atTop 0)).exists
    linarith [hS t ht.2, ht.1]
  -- so `E → 0` and `I → 0`
  have hQ0 : Tendsto Q atTop (𝓝 0) := by
    rw [hL] at hQL
    exact hQL
  have hE0 : Tendsto (fun t => (x t).2.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ0
      (eventually_atTop.2 ⟨0, fun t ht => hE t ht⟩)
      (eventually_atTop.2 ⟨0, fun t ht => by simp only [hQ]; linarith [hBI t ht, hI t ht]⟩)
  have hI0 : Tendsto (fun t => (x t).2.2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ0
      (eventually_atTop.2 ⟨0, fun t ht => hI t ht⟩)
      (eventually_atTop.2 ⟨0, fun t ht => by simp only [hQ]; linarith [hBI t ht, hE t ht]⟩)
  exact hS1.prodMk_nhds (hE0.prodMk_nhds hI0)

-- When `R₀ ≤ 1`, every solution in the closed orthant tends to `(1, 0, 0)`: from time `1` on, the
-- susceptible fraction is positive.
theorem seir_tendsto (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR0 : seirR0 h g μ δ θ ≤ 1) {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}) :
    Tendsto x atTop (𝓝 (1, 0, 0)) := by
  have hyc : IsIntegralCurveOn (fun t => x (t + 1)) (fun _ => seirField h g μ δ θ) (Ici 0) :=
    (hx.comp_add 1).mono fun t ht => by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
      exact mem_Ici.2 (by linarith [mem_Ici.1 ht])
  have hy0 : 0 < (x (0 + 1)).1 := by
    rw [zero_add]
    exact seir_fst_pos hinc hμ hx hD one_pos
  have hlim := seir_tendsto_of_fst_pos hinc hμ hδ hθ hR0 hyc
    (fun t ht => hD (t + 1) (by linarith)) hy0
  exact (tendsto_map'_iff.2 hlim).mono_left (map_add_atTop_eq (1 : ℝ)).ge

-- Along a solution in the closed orthant with `E(0) > 0`, `E` is positive at every time `t ≥ 0`,
-- since `E' ≥ -(θ + μ) E`.
theorem seir_snd_pos (hinc : Incidence h g)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).2.1) {t : ℝ} (ht : 0 ≤ t) : 0 < (x t).2.1 :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (u := fun s => (x s).2.1) (k := θ + μ) (fun s hs => seir_hasDerivWithinAt_snd hx hs)
    (fun s hs => by
      have := mul_nonneg (hinc.h_nonneg (hD s hs).1) (hinc.g_nonneg (hD s hs).2.2)
      linarith) h0 ht

-- Along a solution in the closed orthant with `I(0) > 0`, `I` is positive at every time `t ≥ 0`,
-- since `I' ≥ -(δ + μ) I`.
theorem seir_thd_pos (hθ : 0 < θ)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).2.2) {t : ℝ} (ht : 0 ≤ t) : 0 < (x t).2.2 :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (u := fun s => (x s).2.2) (k := δ + μ) (fun s hs => seir_hasDerivWithinAt_thd hx hs)
    (fun s hs => by
      have := mul_nonneg hθ.le (hD s hs).2.1
      linarith) h0 ht

-- Along a solution in the closed orthant with `E(0) + I(0) > 0`, the three fractions are positive
-- at every time `t > 0`: if `I(0) > 0`, `I` stays positive and `E` becomes positive at once, where
-- `E' = h(S) g(I) > 0` at `E = 0`; if `I(0) = 0`, then `E(0) > 0`, `E` stays positive and `I`
-- becomes positive at once, where `I' = θ E > 0` at `I = 0`.
theorem seir_pos_of_add_pos (hinc : Incidence h g) (hμ : 0 < μ) (hθ : 0 < θ)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).2.1 + (x 0).2.2) {t : ℝ} (ht : 0 < t) :
    0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 := by
  have hS := seir_fst_pos hinc hμ hx hD ht
  rcases (hD 0 le_rfl).2.2.eq_or_lt with hI0 | hI0
  · have hE : ∀ s, 0 ≤ s → 0 < (x s).2.1 := fun s hs =>
      seir_snd_pos hinc hx hD (by linarith) hs
    refine ⟨hS, hE t ht.le, ?_⟩
    refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
      (x := fun s => (x s).2.2) (fun s hs => (hD s hs).2.2)
      ((seir_hasDerivWithinAt_thd hx ht.le).hasDerivAt (Ici_mem_nhds ht)) ht fun hz => ?_
    have hz' : (x t).2.2 = 0 := hz
    rw [hz', mul_zero, sub_zero]
    exact mul_pos hθ (hE t ht.le)
  · have hI : ∀ s, 0 ≤ s → 0 < (x s).2.2 := fun s hs => seir_thd_pos hθ hx hD hI0 hs
    refine ⟨hS, ?_, hI t ht.le⟩
    refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
      (x := fun s => (x s).2.1) (fun s hs => (hD s hs).2.1)
      ((seir_hasDerivWithinAt_snd hx ht.le).hasDerivAt (Ici_mem_nhds ht)) ht fun hz => ?_
    have hz' : (x t).2.1 = 0 := hz
    rw [hz', mul_zero, sub_zero]
    exact mul_pos (hinc.h_pos hS) (hinc.g_pos (hI t ht.le))

-- Along a solution in the closed orthant with `S(0), E(0), I(0) > 0`, the three fractions are
-- positive at every time `t ≥ 0`.
theorem seir_pos_of_pos (hinc : Incidence h g) (hμ : 0 < μ) (hθ : 0 < θ)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h01 : 0 < (x 0).1) (h02 : 0 < (x 0).2.1) (h03 : 0 < (x 0).2.2) {t : ℝ} (ht : 0 ≤ t) :
    0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 := by
  refine ⟨?_, seir_snd_pos hinc hx hD h02 ht, seir_thd_pos hθ hx hD h03 ht⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact h01
  · exact seir_fst_pos hinc hμ hx hD ht

-- Along a solution in the closed orthant,
-- `S(t) + E(t) + I(t) ≤ 1 + max (S(0) + E(0) + I(0) - 1) 0`, since
-- `(S + E + I)' = μ - μ S - μ E - (δ + μ) I ≤ μ - μ (S + E + I)`.
theorem seir_sum_le (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}) {t : ℝ}
    (ht : 0 ≤ t) :
    (x t).1 + (x t).2.1 + (x t).2.2 ≤ 1 + max ((x 0).1 + (x 0).2.1 + (x 0).2.2 - 1) 0 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (x s).1 + (x s).2.1 + (x s).2.2)
      (μ - μ * (x s).1 - μ * (x s).2.1 - (δ + μ) * (x s).2.2) (Ici 0) s := fun s hs => by
    convert ((seir_hasDerivWithinAt_fst hx hs).add (seir_hasDerivWithinAt_snd hx hs)).add
      (seir_hasDerivWithinAt_thd hx hs) using 1
    ring
  have hb := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
    (f := fun s => (x s).1 + (x s).2.1 + (x s).2.2)
    (f' := fun s => μ - μ * (x s).1 - μ * (x s).2.1 - (δ + μ) * (x s).2.2) (t₀ := 0) (K := μ)
    (k := μ) hμ (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s hs).mono (Ici_subset_Ici.2 hs))
    (fun s hs => by nlinarith [mul_nonneg hδ (hD s hs).2.2]) ht
  have hexp : Real.exp (-(μ * (t - 0))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmax : 0 ≤ max ((x 0).1 + (x 0).2.1 + (x 0).2.2 - μ / μ) 0 := le_max_right _ _
  rw [div_self hμ.ne'] at hb hmax
  have := mul_le_mul_of_nonneg_left hexp hmax
  linarith

-- The endemic Lyapunov function `Φ_h(S) + Φ_id(E) + B Φ_g(I)` along a solution, at a time with
-- `S, E, I > 0`.
theorem seir_endemic_hasDerivWithinAt_lyapunov (hinc : Incidence h g) {e : ℝ × ℝ × ℝ}
    (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (x t).1) (hE : 0 < (x t).2.1) (hI : 0 < (x t).2.2) :
    HasDerivWithinAt (fun s => lyapunovIntegral h e.1 (x s).1 +
        lyapunovIntegral id e.2.1 (x s).2.1 + (θ + μ) / θ * lyapunovIntegral g e.2.2 (x s).2.2)
      ((1 - h e.1 / h (x t).1) * (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) +
        (1 - e.2.1 / (x t).2.1) * (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1) +
        (θ + μ) / θ * ((1 - g e.2.2 / g (x t).2.2) * (θ * (x t).2.1 - (δ + μ) * (x t).2.2)))
      (Ici 0) t := by
  have h1 : HasDerivAt (lyapunovIntegral h e.1) (1 - h e.1 / h (x t).1) (x t).1 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_h_Ioi (fun _ hs => hinc.h_pos hs) he1 hS
  have h2 : HasDerivAt (lyapunovIntegral id e.2.1) (1 - e.2.1 / (x t).2.1) (x t).2.1 :=
    hasDerivAt_lyapunovIntegral continuousOn_id (fun _ hs => hs) he2 hE
  have h3 : HasDerivAt (lyapunovIntegral g e.2.2) (1 - g e.2.2 / g (x t).2.2) (x t).2.2 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_g_Ioi (fun _ hs => hinc.g_pos hs) he3 hI
  exact ((HasDerivAt.comp_hasDerivWithinAt_of_eq t h1 (seir_hasDerivWithinAt_fst hx ht) rfl).add
    (HasDerivAt.comp_hasDerivWithinAt_of_eq t h2 (seir_hasDerivWithinAt_snd hx ht) rfl)).add
    ((HasDerivAt.comp_hasDerivWithinAt_of_eq t h3 (seir_hasDerivWithinAt_thd hx ht)
      rfl).const_mul _)

-- At a zero `(S*, E*, I*)` of the field with positive coordinates, the endemic Lyapunov function is
-- nonincreasing along a solution with `S, E, I > 0` on `[0, ∞)`.
theorem seir_endemic_lyapunov_antitoneOn (hinc : Incidence h g) (hμ : 0 < μ) (hθ : 0 < θ)
    {e : ℝ × ℝ × ℝ} (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2)
    (he : seirField h g μ δ θ e = 0)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2) :
    AntitoneOn (fun t => lyapunovIntegral h e.1 (x t).1 + lyapunovIntegral id e.2.1 (x t).2.1 +
      (θ + μ) / θ * lyapunovIntegral g e.2.2 (x t).2.2) (Ici 0) := by
  intro s hs t _ hst
  have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) hs hst
    (fun τ hτ => seir_endemic_hasDerivWithinAt_lyapunov hinc he1 he2 he3 hx hτ (hpos τ hτ).1
      (hpos τ hτ).2.1 (hpos τ hτ).2.2) fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      have h1 := seir_endemic_lyapunov_deriv_le hinc hθ he1 he2 he3 he (hpos τ hτ0).1
        (hpos τ hτ0).2.1 (hpos τ hτ0).2.2
      have h2 := mul_nonneg hμ.le (mul_one_sub_div_nonneg (fun _ hs => hinc.h_pos hs)
        hinc.strictMonoOn_h_Ioi he1 (hpos τ hτ0).1)
      linarith
  linarith

-- A zero `(S*, E*, I*)` of the field with positive coordinates is Lyapunov stable for the
-- solutions in the closed orthant.
theorem seir_endemic_lyapunovStable (hinc : Incidence h g) (hμ : 0 < μ) (hθ : 0 < θ)
    {e : ℝ × ℝ × ℝ} (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2)
    (he : seirField h g μ δ θ e = 0) :
    ∀ ε > 0, ∃ δ' > 0, ∀ x : ℝ → ℝ × ℝ × ℝ,
      IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}) →
      dist (x 0) e < δ' → ∀ t, 0 ≤ t → dist (x t) e < ε := by
  intro ε hε
  have hch := hinc.continuousOn_h_Ioi
  have hph : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hmh := hinc.strictMonoOn_h_Ioi
  have hci : ContinuousOn (id : ℝ → ℝ) (Ioi 0) := continuousOn_id
  have hpi : ∀ x : ℝ, 0 < x → 0 < id x := fun _ hx => hx
  have hmi : StrictMonoOn (id : ℝ → ℝ) (Ioi 0) := strictMono_id.strictMonoOn _
  have hcg := hinc.continuousOn_g_Ioi
  have hpg : ∀ x, 0 < x → 0 < g x := fun _ hx => hinc.g_pos hx
  have hmg := hinc.strictMonoOn_g_Ioi
  have hB : 0 < (θ + μ) / θ := div_pos (by linarith) hθ
  set ε' := min ε (min (e.1 / 2) (min (e.2.1 / 2) (e.2.2 / 2))) with hε'
  have hε'pos : 0 < ε' :=
    lt_min hε (lt_min (half_pos he1) (lt_min (half_pos he2) (half_pos he3)))
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'1 : ε' ≤ e.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'2 : ε' ≤ e.2.1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε'3 : ε' ≤ e.2.2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm1 := lyapunovIntegral_pos hch hph hmh he1 (x := e.1 - ε') (by linarith) (by linarith)
  have hm2 := lyapunovIntegral_pos hch hph hmh he1 (x := e.1 + ε') (by linarith) (by linarith)
  have hm3 := lyapunovIntegral_pos hci hpi hmi he2 (x := e.2.1 - ε') (by linarith) (by linarith)
  have hm4 := lyapunovIntegral_pos hci hpi hmi he2 (x := e.2.1 + ε') (by linarith) (by linarith)
  have hm5 := lyapunovIntegral_pos hcg hpg hmg he3 (x := e.2.2 - ε') (by linarith) (by linarith)
  have hm6 := lyapunovIntegral_pos hcg hpg hmg he3 (x := e.2.2 + ε') (by linarith) (by linarith)
  set m := min (min (lyapunovIntegral h e.1 (e.1 - ε')) (lyapunovIntegral h e.1 (e.1 + ε')))
    (min (min (lyapunovIntegral id e.2.1 (e.2.1 - ε')) (lyapunovIntegral id e.2.1 (e.2.1 + ε')))
      ((θ + μ) / θ * min (lyapunovIntegral g e.2.2 (e.2.2 - ε'))
        (lyapunovIntegral g e.2.2 (e.2.2 + ε')))) with hm
  have hmpos : 0 < m :=
    lt_min (lt_min hm1 hm2) (lt_min (lt_min hm3 hm4) (mul_pos hB (lt_min hm5 hm6)))
  have hm_1 : m ≤ lyapunovIntegral h e.1 (e.1 - ε') := (min_le_left _ _).trans (min_le_left _ _)
  have hm_2 : m ≤ lyapunovIntegral h e.1 (e.1 + ε') := (min_le_left _ _).trans (min_le_right _ _)
  have hm_3 : m ≤ lyapunovIntegral id e.2.1 (e.2.1 - ε') :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm_4 : m ≤ lyapunovIntegral id e.2.1 (e.2.1 + ε') :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm_5 : m ≤ (θ + μ) / θ * lyapunovIntegral g e.2.2 (e.2.2 - ε') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le))
  have hm_6 : m ≤ (θ + μ) / θ * lyapunovIntegral g e.2.2 (e.2.2 + ε') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le))
  obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hch hph he1 he1).continuousAt (m / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hci hpi he2 he2).continuousAt (m / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, hc3⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hcg hpg he3 he3).continuousAt (m / 3 / ((θ + μ) / θ))
      (div_pos (by positivity) hB)
  refine ⟨min (min δ₁ (min δ₂ δ₃)) (min (e.1 / 2) (min (e.2.1 / 2) (e.2.2 / 2))),
    lt_min (lt_min hδ₁ (lt_min hδ₂ hδ₃))
      (lt_min (half_pos he1) (lt_min (half_pos he2) (half_pos he3))),
    fun x hx hD hx0 t ht => ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hx0 ⊢
  obtain ⟨hS0, hEI0⟩ := max_lt_iff.1 hx0
  obtain ⟨hE0, hI0⟩ := max_lt_iff.1 hEI0
  have hS0δ : |(x 0).1 - e.1| < δ₁ := hS0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hE0δ : |(x 0).2.1 - e.2.1| < δ₂ :=
    hE0.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hI0δ : |(x 0).2.2 - e.2.2| < δ₃ :=
    hI0.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hS0h : |(x 0).1 - e.1| < e.1 / 2 :=
    hS0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hE0h : |(x 0).2.1 - e.2.1| < e.2.1 / 2 :=
    hE0.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hI0h : |(x 0).2.2 - e.2.2| < e.2.2 / 2 :=
    hI0.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h01 : 0 < (x 0).1 := by linarith [(abs_lt.1 hS0h).1]
  have h02 : 0 < (x 0).2.1 := by linarith [(abs_lt.1 hE0h).1]
  have h03 : 0 < (x 0).2.2 := by linarith [(abs_lt.1 hI0h).1]
  have hΦ1 : lyapunovIntegral h e.1 (x 0).1 < m / 3 := by
    have := hc1 (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hΦ2 : lyapunovIntegral id e.2.1 (x 0).2.1 < m / 3 := by
    have := hc2 (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hΦ3 : (θ + μ) / θ * lyapunovIntegral g e.2.2 (x 0).2.2 < m / 3 := by
    have := hc3 (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (lt_div_iff₀' hB).1 ((le_abs_self _).trans_lt this)
  have hpos := fun s (hs : 0 ≤ s) => seir_pos_of_pos hinc hμ hθ hx hD h01 h02 h03 hs
  have hWt : lyapunovIntegral h e.1 (x t).1 + lyapunovIntegral id e.2.1 (x t).2.1 +
        (θ + μ) / θ * lyapunovIntegral g e.2.2 (x t).2.2 ≤
      lyapunovIntegral h e.1 (x 0).1 + lyapunovIntegral id e.2.1 (x 0).2.1 +
        (θ + μ) / θ * lyapunovIntegral g e.2.2 (x 0).2.2 :=
    seir_endemic_lyapunov_antitoneOn hinc hμ hθ he1 he2 he3 he hx hpos (mem_Ici.2 le_rfl)
      (mem_Ici.2 ht) ht
  have hΦS := lyapunovIntegral_nonneg hch hph hmh he1 (hpos t ht).1
  have hΦE := lyapunovIntegral_nonneg hci hpi hmi he2 (hpos t ht).2.1
  have hΦI := mul_nonneg hB.le (lyapunovIntegral_nonneg hcg hpg hmg he3 (hpos t ht).2.2)
  refine max_lt ((abs_sub_lt_of_lyapunovIntegral_lt hch hph hmh he1 hε'pos (by linarith)
    (hpos t ht).1 (by linarith) (by linarith)).trans_le hε'ε) (max_lt ?_ ?_)
  · exact (abs_sub_lt_of_lyapunovIntegral_lt hci hpi hmi he2 hε'pos (by linarith)
      (hpos t ht).2.1 (by linarith) (by linarith)).trans_le hε'ε
  · exact (abs_sub_lt_of_lyapunovIntegral_lt hcg hpg hmg he3 hε'pos (by linarith)
      (hpos t ht).2.2 (lt_of_mul_lt_mul_left (by linarith) hB.le)
      (lt_of_mul_lt_mul_left (by linarith) hB.le)).trans_le hε'ε

-- At a zero `(S*, E*, I*)` of the field with positive coordinates, every solution with two-sided
-- derivatives at every `t ≥ 0` whose three fractions stay positive tends to `(S*, E*, I*)`. The
-- dissipation of the endemic Lyapunov function gives `S → S*` (`tendsto_of_dissipation`). Since
-- `S'` is uniformly continuous, Barbălat's lemma gives `S' → 0`, so that
-- `h(S) g(I) → μ - μ S* = h(S*) g(I*)` and `I → I*`; since `I'` is uniformly continuous, it then
-- gives `I' → 0`, so that `θ E → (δ + μ) I* = θ E*`.
theorem seir_endemic_tendsto_of_pos (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hθ : 0 < θ) {e : ℝ × ℝ × ℝ} (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2)
    (he : seirField h g μ δ θ e = 0)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (seirField h g μ δ θ (x t)) t)
    (hpos : ∀ t, 0 ≤ t → 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2) :
    Tendsto x atTop (𝓝 e) := by
  have hch := hinc.continuousOn_h_Ioi
  have hph : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hmh := hinc.strictMonoOn_h_Ioi
  have hcg := hinc.continuousOn_g_Ioi
  have hpg : ∀ x, 0 < x → 0 < g x := fun _ hx => hinc.g_pos hx
  have hmg := hinc.strictMonoOn_g_Ioi
  have hB : 0 < (θ + μ) / θ := div_pos (by linarith) hθ
  have e1 : μ - h e.1 * g e.2.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have e3 : θ * e.2.1 - (δ + μ) * e.2.2 = 0 := congrArg (fun q => q.2.2) he
  have hxc : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0) := fun t ht =>
    (hx t ht).hasDerivWithinAt
  have hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} :=
    fun t ht => ⟨(hpos t ht).1.le, (hpos t ht).2.1.le, (hpos t ht).2.2.le⟩
  -- two-sided derivatives of the three coordinates
  have hxS : ∀ t, 0 ≤ t → HasDerivAt (fun s => (x s).1)
      (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) t := fun t ht =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t ht)
  have hx2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => (x s).2)
      (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1, θ * (x t).2.1 - (δ + μ) * (x t).2.2) t :=
    fun t ht => (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t ht)
  have hxE : ∀ t, 0 ≤ t → HasDerivAt (fun s => (x s).2.1)
      (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1) t := fun t ht => by
    have h2 := hx2 t ht
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivAt t h2
  have hxI : ∀ t, 0 ≤ t → HasDerivAt (fun s => (x s).2.2)
      (θ * (x t).2.1 - (δ + μ) * (x t).2.2) t := fun t ht => by
    have h2 := hx2 t ht
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivAt t h2
  -- bounds: `S, E, I ≤ 1 + max (S(0) + E(0) + I(0) - 1) 0` (`seir_sum_le`), and bounds on the
  -- three derivatives
  set Bt := 1 + max ((x 0).1 + (x 0).2.1 + (x 0).2.2 - 1) 0 with hBt
  have hBt0 : 0 ≤ Bt := by
    have := le_max_right ((x 0).1 + (x 0).2.1 + (x 0).2.2 - 1) 0
    linarith
  have hSB : ∀ t, 0 ≤ t → (x t).1 ≤ Bt := fun t ht => by
    have := seir_sum_le hμ hδ hxc hD ht
    linarith [(hpos t ht).2.1, (hpos t ht).2.2]
  have hEB : ∀ t, 0 ≤ t → (x t).2.1 ≤ Bt := fun t ht => by
    have := seir_sum_le hμ hδ hxc hD ht
    linarith [(hpos t ht).1, (hpos t ht).2.2]
  have hIB : ∀ t, 0 ≤ t → (x t).2.2 ≤ Bt := fun t ht => by
    have := seir_sum_le hμ hδ hxc hD ht
    linarith [(hpos t ht).1, (hpos t ht).2.1]
  have hH : 0 ≤ h Bt := hinc.h_nonneg hBt0
  have hG : 0 ≤ g Bt := hinc.g_nonneg hBt0
  have hSM : ∀ t, 0 ≤ t → |μ - h (x t).1 * g (x t).2.2 - μ * (x t).1| ≤
      μ + μ * Bt + h Bt * g Bt := fun t ht =>
    abs_susceptible_deriv_le hinc hμ (hpos t ht).1.le (hSB t ht)
      (hinc.g_nonneg (hpos t ht).2.2.le) (hinc.g_le (hpos t ht).2.2.le (hIB t ht))
  have hEM : ∀ t, 0 ≤ t → |h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1| ≤
      h Bt * g Bt + (θ + μ) * Bt := fun t ht => by
    have hh := hinc.h_le (hpos t ht).1.le (hSB t ht)
    have hg := hinc.g_le (hpos t ht).2.2.le (hIB t ht)
    have hh0 := hinc.h_nonneg (hpos t ht).1.le
    have hg0 := hinc.g_nonneg (hpos t ht).2.2.le
    have hp1 : h (x t).1 * g (x t).2.2 ≤ h Bt * g Bt := mul_le_mul hh hg hg0 (hh0.trans hh)
    have hp0 := mul_nonneg hh0 hg0
    have hq1 : (θ + μ) * (x t).2.1 ≤ (θ + μ) * Bt :=
      mul_le_mul_of_nonneg_left (hEB t ht) (by linarith)
    have hq0 : 0 ≤ (θ + μ) * (x t).2.1 := mul_nonneg (by linarith) (hpos t ht).2.1.le
    rw [abs_le]
    constructor <;> linarith
  have hIM : ∀ t, 0 ≤ t → |θ * (x t).2.1 - (δ + μ) * (x t).2.2| ≤ θ * Bt + (δ + μ) * Bt :=
    fun t ht => by
    have h1 : θ * (x t).2.1 ≤ θ * Bt := mul_le_mul_of_nonneg_left (hEB t ht) hθ.le
    have h2 : 0 ≤ θ * (x t).2.1 := mul_nonneg hθ.le (hpos t ht).2.1.le
    have h3 : (δ + μ) * (x t).2.2 ≤ (δ + μ) * Bt :=
      mul_le_mul_of_nonneg_left (hIB t ht) (by linarith)
    have h4 : 0 ≤ (δ + μ) * (x t).2.2 := mul_nonneg (by linarith) (hpos t ht).2.2.le
    rw [abs_le]
    constructor <;> linarith
  -- a coordinate with a bounded derivative is uniformly continuous on `[0, ∞)`
  have huc : ∀ (f f' : ℝ → ℝ) (M : ℝ), (∀ t, 0 ≤ t → HasDerivAt f (f' t) t) →
      (∀ t, 0 ≤ t → |f' t| ≤ M) → UniformContinuousOn f (Ici 0) := fun f f' M hf hM => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
    refine ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := ⟨M, hM0⟩)
      (fun t ht => (hf t ht).hasDerivWithinAt) fun t ht => ?_).uniformContinuousOn
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact hM t ht
  have hSuc := huc _ _ _ hxS hSM
  have hEuc := huc _ _ _ hxE hEM
  have hIuc := huc _ _ _ hxI hIM
  -- the Lyapunov function `W = V ∘ x`, its dissipation, and `S → S*`
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => lyapunovIntegral h e.1 (x s).1 +
        lyapunovIntegral id e.2.1 (x s).2.1 + (θ + μ) / θ * lyapunovIntegral g e.2.2 (x s).2.2)
      ((1 - h e.1 / h (x t).1) * (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) +
        (1 - e.2.1 / (x t).2.1) * (h (x t).1 * g (x t).2.2 - (θ + μ) * (x t).2.1) +
        (θ + μ) / θ * ((1 - g e.2.2 / g (x t).2.2) * (θ * (x t).2.1 - (δ + μ) * (x t).2.2)))
      (Ici 0) t := fun t ht =>
    seir_endemic_hasDerivWithinAt_lyapunov hinc he1 he2 he3 hxc ht (hpos t ht).1 (hpos t ht).2.1
      (hpos t ht).2.2
  obtain ⟨hS1, -⟩ := tendsto_of_dissipation hph hmh he1 hμ (fun t ht => (hxS t ht).hasDerivWithinAt)
    (fun t ht => (hpos t ht).1) hSM hWw
    (fun t ht => add_nonneg (add_nonneg (lyapunovIntegral_nonneg hch hph hmh he1 (hpos t ht).1)
      (lyapunovIntegral_nonneg continuousOn_id (fun _ hs => hs) (strictMono_id.strictMonoOn _) he2
        (hpos t ht).2.1))
      (mul_nonneg hB.le (lyapunovIntegral_nonneg hcg hpg hmg he3 (hpos t ht).2.2)))
    fun t ht => seir_endemic_lyapunov_deriv_le hinc hθ he1 he2 he3 he (hpos t ht).1
      (hpos t ht).2.1 (hpos t ht).2.2
  -- `S'` is uniformly continuous on `[0, ∞)`, so `S' → 0` (Barbălat)
  have hhS : UniformContinuousOn (h ∘ fun t => (x t).1) (Ici 0) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hinc.contDiffOn_h.continuousOn.mono Icc_subset_Ici_self)).comp hSuc
      fun t ht => ⟨(hpos t ht).1.le, hSB t ht⟩
  have hgI : UniformContinuousOn (g ∘ fun t => (x t).2.2) (Ici 0) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hinc.contDiffOn_g.continuousOn.mono Icc_subset_Ici_self)).comp hIuc
      fun t ht => ⟨(hpos t ht).2.2.le, hIB t ht⟩
  have hS'uc : UniformContinuousOn (fun t => μ - h (x t).1 * g (x t).2.2 - μ * (x t).1)
      (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff] at hhS hgI hSuc ⊢
    intro ε hε
    have hη : 0 < ε / (2 * (h Bt + g Bt + μ + 1)) := by positivity
    obtain ⟨d1, hd1, k1⟩ := hhS _ hη
    obtain ⟨d2, hd2, k2⟩ := hgI _ hη
    obtain ⟨d3, hd3, k3⟩ := hSuc _ hη
    refine ⟨min d1 (min d2 d3), lt_min hd1 (lt_min hd2 hd3), fun s hs t ht hst => ?_⟩
    have a1 := k1 s hs t ht (hst.trans_le (min_le_left _ _))
    have a2 := k2 s hs t ht (hst.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have a3 := k3 s hs t ht (hst.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [Function.comp_apply, Real.dist_eq] at a1 a2 a3 ⊢
    have bs0 := hinc.h_nonneg (hpos s hs).1.le
    have bsB := hinc.h_le (hpos s hs).1.le (hSB s hs)
    have ct0 := hinc.g_nonneg (hpos t ht).2.2.le
    have ctB := hinc.g_le (hpos t ht).2.2.le (hIB t ht)
    have hsplit : μ - h (x s).1 * g (x s).2.2 - μ * (x s).1 -
        (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) =
        -(h (x s).1 * (g (x s).2.2 - g (x t).2.2)) +
          (-(g (x t).2.2 * (h (x s).1 - h (x t).1)) + -(μ * ((x s).1 - (x t).1))) := by
      ring
    have hb : |μ - h (x s).1 * g (x s).2.2 - μ * (x s).1 -
        (μ - h (x t).1 * g (x t).2.2 - μ * (x t).1)| ≤
        h (x s).1 * |g (x s).2.2 - g (x t).2.2| +
          (g (x t).2.2 * |h (x s).1 - h (x t).1| + μ * |(x s).1 - (x t).1|) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ((abs_add_le _ _).trans
        (le_of_eq ?_)))
      · rw [abs_neg, abs_mul, abs_of_nonneg bs0]
      · rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg ct0, abs_of_pos hμ]
    have b1 : h (x s).1 * |g (x s).2.2 - g (x t).2.2| ≤
        h Bt * (ε / (2 * (h Bt + g Bt + μ + 1))) :=
      mul_le_mul bsB a2.le (abs_nonneg _) hH
    have b2 : g (x t).2.2 * |h (x s).1 - h (x t).1| ≤
        g Bt * (ε / (2 * (h Bt + g Bt + μ + 1))) :=
      mul_le_mul ctB a1.le (abs_nonneg _) hG
    have b3 : μ * |(x s).1 - (x t).1| ≤ μ * (ε / (2 * (h Bt + g Bt + μ + 1))) :=
      mul_le_mul_of_nonneg_left a3.le hμ.le
    have hc : h Bt * (ε / (2 * (h Bt + g Bt + μ + 1))) +
        (g Bt * (ε / (2 * (h Bt + g Bt + μ + 1))) + μ * (ε / (2 * (h Bt + g Bt + μ + 1)))) <
        ε := by
      rw [← add_mul, ← add_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε (show 0 < h Bt + g Bt + μ + 2 by linarith)]
    linarith
  have hS'0 : Tendsto (fun t => μ - h (x t).1 * g (x t).2.2 - μ * (x t).1) atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn hS1 hxS hS'uc
  -- so `h(S) g(I) → μ - μ S* = h(S*) g(I*)`, `g(I) → g(I*)` and `I → I*`
  have hP : Tendsto (fun t => h (x t).1 * g (x t).2.2) atTop (𝓝 (h e.1 * g e.2.2)) := by
    have := ((tendsto_const_nhds (x := μ)).sub (hS1.const_mul μ)).sub hS'0
    rw [show μ - μ * e.1 - 0 = h e.1 * g e.2.2 by linarith] at this
    exact this.congr fun t => by ring
  have hgI1 : Tendsto (fun t => g (x t).2.2) atTop (𝓝 (g e.2.2)) := by
    have := hP.div ((hinc.continuousAt_h he1).tendsto.comp hS1) (hinc.h_pos he1).ne'
    rw [mul_div_cancel_left₀ _ (hinc.h_pos he1).ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_div_cancel_left₀ _ (hinc.h_pos (hpos t ht).1).ne'
  have hI1 : Tendsto (fun t => (x t).2.2) atTop (𝓝 e.2.2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' := min ε (e.2.2 / 2) with hε'
    have hε'pos : 0 < ε' := lt_min hε (half_pos he3)
    have hε'ε : ε' ≤ ε := min_le_left _ _
    have hε'3 : ε' ≤ e.2.2 / 2 := min_le_right _ _
    have hlo : g (e.2.2 - ε') < g e.2.2 :=
      hmg (show (0 : ℝ) < e.2.2 - ε' by linarith) he3 (by linarith)
    have hhi : g e.2.2 < g (e.2.2 + ε') :=
      hmg he3 (show (0 : ℝ) < e.2.2 + ε' by linarith) (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hgI1.eventually (Ioo_mem_nhds hlo hhi)).and (eventually_ge_atTop 0))
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨⟨k1, k2⟩, ht0⟩ := hT t ht
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra hc
      push Not at hc
      have := hmg.monotoneOn (hpos t ht0).2.2 (show (0 : ℝ) < e.2.2 - ε' by linarith)
        (show (x t).2.2 ≤ e.2.2 - ε' by linarith)
      linarith
    · by_contra hc
      push Not at hc
      have := hmg.monotoneOn (show (0 : ℝ) < e.2.2 + ε' by linarith) (hpos t ht0).2.2
        (show e.2.2 + ε' ≤ (x t).2.2 by linarith)
      linarith
  -- `I'` is uniformly continuous on `[0, ∞)`, so `I' → 0` (Barbălat), and `E → E*`
  have hI'uc : UniformContinuousOn (fun t => θ * (x t).2.1 - (δ + μ) * (x t).2.2) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff] at hEuc hIuc ⊢
    intro ε hε
    have hη : 0 < ε / (2 * (θ + δ + μ + 1)) := div_pos hε (by linarith)
    obtain ⟨d1, hd1, k1⟩ := hEuc _ hη
    obtain ⟨d2, hd2, k2⟩ := hIuc _ hη
    refine ⟨min d1 d2, lt_min hd1 hd2, fun s hs t ht hst => ?_⟩
    have a1 := k1 s hs t ht (hst.trans_le (min_le_left _ _))
    have a2 := k2 s hs t ht (hst.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at a1 a2 ⊢
    have hsplit : θ * (x s).2.1 - (δ + μ) * (x s).2.2 - (θ * (x t).2.1 - (δ + μ) * (x t).2.2) =
        θ * ((x s).2.1 - (x t).2.1) + -((δ + μ) * ((x s).2.2 - (x t).2.2)) := by
      ring
    have hb : |θ * (x s).2.1 - (δ + μ) * (x s).2.2 - (θ * (x t).2.1 - (δ + μ) * (x t).2.2)| ≤
        θ * |(x s).2.1 - (x t).2.1| + (δ + μ) * |(x s).2.2 - (x t).2.2| := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hθ, abs_of_nonneg (by linarith : (0 : ℝ) ≤ δ + μ)]
    have b1 : θ * |(x s).2.1 - (x t).2.1| ≤ θ * (ε / (2 * (θ + δ + μ + 1))) :=
      mul_le_mul_of_nonneg_left a1.le hθ.le
    have b2 : (δ + μ) * |(x s).2.2 - (x t).2.2| ≤ (δ + μ) * (ε / (2 * (θ + δ + μ + 1))) :=
      mul_le_mul_of_nonneg_left a2.le (by linarith)
    have hc : θ * (ε / (2 * (θ + δ + μ + 1))) + (δ + μ) * (ε / (2 * (θ + δ + μ + 1))) < ε := by
      rw [← add_mul, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos hε (show 0 < θ + δ + μ + 2 by linarith)]
    linarith
  have hI'0 : Tendsto (fun t => θ * (x t).2.1 - (δ + μ) * (x t).2.2) atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn hI1 hxI hI'uc
  have hE1 : Tendsto (fun t => (x t).2.1) atTop (𝓝 e.2.1) := by
    have := (hI'0.add (hI1.const_mul (δ + μ))).const_mul θ⁻¹
    rw [zero_add, ← show θ * e.2.1 = (δ + μ) * e.2.2 by linarith, ← mul_assoc,
      inv_mul_cancel₀ hθ.ne', one_mul] at this
    exact this.congr fun t => by rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  exact hS1.prodMk_nhds (hE1.prodMk_nhds hI1)

-- At a zero `(S*, E*, I*)` of the field with positive coordinates, every solution in the closed
-- orthant with `E(0) + I(0) > 0` tends to `(S*, E*, I*)`: from time `1` on, its three fractions are
-- positive (`seir_pos_of_add_pos`) and it has two-sided derivatives.
theorem seir_endemic_tendsto (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    {e : ℝ × ℝ × ℝ} (he1 : 0 < e.1) (he2 : 0 < e.2.1) (he3 : 0 < e.2.2)
    (he : seirField h g μ δ θ e = 0)
    (hx : IsIntegralCurveOn x (fun _ => seirField h g μ δ θ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2})
    (h0 : 0 < (x 0).2.1 + (x 0).2.2) : Tendsto x atTop (𝓝 e) := by
  have hlim := seir_endemic_tendsto_of_pos hinc hμ hδ hθ he1 he2 he3 he
    (x := fun t => x (t + 1))
    (fun t ht => ((hx (t + 1) (mem_Ici.2 (by linarith))).hasDerivAt
      (Ici_mem_nhds (by linarith))).comp_add_const t 1)
    fun t ht => seir_pos_of_add_pos hinc hμ hθ hx hD h0 (by linarith)
  exact (tendsto_map'_iff.2 hlim).mono_left (map_add_atTop_eq (1 : ℝ)).ge

end Curve

end SEIR

/-- **Korobeinikov–Maini theorem, disease-free case, SIR.** Theorem 4.1(ii) of Korobeinikov and
Maini (2005), with `B = 1`, under the adapted incidence hypotheses `Incidence` in place of
(2.1)–(2.3). With `μ > 0`, `δ ≥ 0` and `R₀ ≤ 1`, the disease-free equilibrium `(1, 0)` is the
only equilibrium in the closed nonnegative quadrant, and it is Lyapunov stable for and attracts
every solution in the closed nonnegative quadrant.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Theorem 4.1 (p. 123), whose proof of (ii) for the
SIR model, through the Lyapunov function `U(S, I) = S - h(1) ∫ dτ / h(τ) + I` (p. 125) and the
asymptotic stability theorem, is only indicated as the same as for the SEIR model (p. 126). Derived
here: that `(1, 0)` is the only equilibrium in the closed quadrant (the source states that there is
no positive one), and the convergence argument, which replaces the asymptotic stability theorem by a
dissipation estimate and handles solutions starting at `S = 0`, where `U` need not be defined. -/
theorem sir_diseaseFree_globallyStable (h g : ℝ → ℝ) (μ δ : ℝ) (hinc : Incidence h g)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hR0 : sirR0 h g μ δ ≤ 1) :
    (∀ e : ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2 → sirField h g μ δ e = 0 → e = (1, 0)) ∧
      GloballyStable (sirField h g μ δ) {x | 0 ≤ x.1 ∧ 0 ≤ x.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2} (1, 0) :=
  ⟨fun _ h1 h2 he => sir_eq_of_field_eq_zero hinc hμ hδ hR0 h1 h2 he,
    sir_lyapunovStable hinc hμ hδ hR0, fun _ hx hD _ => sir_tendsto hinc hμ hδ hR0 hx hD⟩

/-- **Korobeinikov–Maini theorem, endemic case, SIR.** Theorem 4.1(i) of Korobeinikov and Maini
(2005), with `B = 1`, under the adapted incidence hypotheses `Incidence` in place of
(2.1)–(2.3). With `μ > 0`, `δ ≥ 0` and `R₀ > 1`, there is a unique equilibrium of (4.1) in the
nonnegative quadrant with `I > 0`; both its coordinates are positive, and it is Lyapunov stable
for solutions in the closed nonnegative quadrant and attracts every such solution with
`I(0) > 0`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Lemma 3.3 (p. 117), for the existence and
uniqueness of the endemic equilibrium of the SIRS model (3.1) (p. 116), of which (4.1) is the case
`α = 0`, `N = 1`, and Theorem 4.1 (p. 123), whose proof of (i) for the SIR model (p. 125) computes
the derivative of the Lyapunov function (4.4), with `C = 0` and `B = 1`, along (4.1), shows it
nonpositive for `S, I > a`, with `a` the small positive lower limit of the integrals in (4.4),
through (4.5) and the monotonicity of `h`, and concludes by the asymptotic stability theorem.
Derived here: the proof of existence and uniqueness, from the strict decrease of
`h(1 - c I) g(I) / I` with `c = (δ + μ) / μ` in place of the source's implicit function argument,
and the convergence argument, which replaces the asymptotic stability theorem by a dissipation
estimate and handles solutions starting at `S = 0`, where (4.4) need not be defined. -/
theorem sir_endemic_globallyStable (h g : ℝ → ℝ) (μ δ : ℝ) (hinc : Incidence h g)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hR0 : 1 < sirR0 h g μ δ) :
    ∃ e : ℝ × ℝ, 0 < e.1 ∧ 0 < e.2 ∧ sirField h g μ δ e = 0 ∧
      (∀ e' : ℝ × ℝ, 0 ≤ e'.1 → 0 < e'.2 → sirField h g μ δ e' = 0 → e' = e) ∧
      GloballyStable (sirField h g μ δ) {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
        {x | 0 ≤ x.1 ∧ 0 < x.2} e := by
  obtain ⟨e, he1, he2, he, huniq⟩ := sir_exists_endemic hinc hμ hδ hR0
  exact ⟨e, he1, he2, he, huniq, sir_endemic_lyapunovStable hinc hμ he1 he2 he,
    fun _ hx hD h0 => sir_endemic_tendsto hinc hμ hδ he1 he2 he hx hD h0.2⟩

/-- **Korobeinikov–Maini theorem, disease-free case, SEIR.** Theorem 4.1(ii) of Korobeinikov and
Maini (2005), under the adapted incidence hypotheses `Incidence` in place of (2.1)–(2.3). With
`μ > 0`, `δ ≥ 0`, `θ > 0` and `R₀ ≤ 1` (the case `R₀ = 1` included), the disease-free
equilibrium `(1, 0, 0)` is the only equilibrium in the closed nonnegative orthant, and it is
Lyapunov stable for and attracts every solution in the closed nonnegative orthant.

Source: A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
models", Math. Med. Biol. 22 (2005) 113–128 (the published version, read in the Oxford Research
Archive's open copy): Lemma 3.8 (p. 120), which states for the SEIRS model (3.6), of which (4.2) is
the case `α = 0`, `N = 1`, that the infection-free equilibrium is, when `R₀ ≤ 1`, the only
nonnegative one and omits the proof, and Theorem 4.1 (p. 123), whose proof of (ii) for the SEIR
model (pp. 125–126) computes the derivative of the Lyapunov function
`U(S, E, I) = S - h(1) ∫ₐˢ dτ / h(τ) + E + B I`, with `B = (θ + μ) / θ` and `a` a small positive
lower limit, along (4.2), bounds it through `g(I) / I ≤ g'(0)` and `R₀ ≤ 1`, and concludes by the
asymptotic stability theorem. Derived here: the proof that `(1, 0, 0)` is the only equilibrium in
the closed orthant, and the convergence argument, which replaces the asymptotic stability theorem by
a dissipation estimate and a lower barrier for `I`, and handles solutions starting at `S = 0`, where
`U` need not be defined. -/
theorem seir_diseaseFree_globallyStable (h g : ℝ → ℝ) (μ δ θ : ℝ) (hinc : Incidence h g)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ) (hR0 : seirR0 h g μ δ θ ≤ 1) :
    (∀ e : ℝ × ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2.1 → 0 ≤ e.2.2 → seirField h g μ δ θ e = 0 →
        e = (1, 0, 0)) ∧
      GloballyStable (seirField h g μ δ θ) {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
        {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} (1, 0, 0) :=
  ⟨fun _ h1 _ h3 he => seir_eq_of_field_eq_zero hinc hμ hδ hθ hR0 h1 h3 he,
    seir_lyapunovStable hinc hμ hδ hθ hR0, fun _ hx hD _ => seir_tendsto hinc hμ hδ hθ hR0 hx hD⟩

/-- **Korobeinikov–Maini theorem, endemic case, SEIR.** Theorem 4.1(i) of Korobeinikov and Maini
(2005), under the adapted incidence hypotheses `Incidence` in place of (2.1)–(2.3). With `μ > 0`,
`δ ≥ 0`, `θ > 0` and `R₀ > 1`, there is a unique equilibrium of (4.2) in the nonnegative orthant
with `I > 0`; all its coordinates are positive, and it is Lyapunov stable for solutions in the
closed nonnegative orthant and attracts every such solution with `E(0) + I(0) > 0`.

Source: A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
models", Math. Med. Biol. 22 (2005) 113–128 (the published version, read in the Oxford Research
Archive's open copy): Lemma 3.8 (p. 120), which states for the SEIRS model (3.6), of which (4.2) is
the case `α = 0`, `N = 1`, that when `R₀ > 1` there is a unique positive endemic equilibrium, and
omits the proof, and Theorem 4.1 (p. 123), whose proof of (i) for the SEIR model (pp. 123–124)
computes the derivative of the Lyapunov function (4.4), with `C = 1` and `B = (θ + μ) / θ`, along
(4.2), shows it nonpositive for `S, E, I > a`, with `a` the small positive lower limit of the
integrals in (4.4), through the inequality between the arithmetic and geometric means, the
monotonicity of `h` and (4.5), and concludes by the asymptotic stability theorem. Derived here: the
proof of existence and uniqueness, by reduction to the SIR model, and the convergence argument,
which replaces the asymptotic stability theorem by a dissipation estimate and Barbălat's lemma, and
handles solutions starting with `S = 0`, `E = 0` or `I = 0`, where (4.4) need not be defined. -/
theorem seir_endemic_globallyStable (h g : ℝ → ℝ) (μ δ θ : ℝ) (hinc : Incidence h g)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hθ : 0 < θ) (hR0 : 1 < seirR0 h g μ δ θ) :
    ∃ e : ℝ × ℝ × ℝ, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2 ∧ seirField h g μ δ θ e = 0 ∧
      (∀ e' : ℝ × ℝ × ℝ, 0 ≤ e'.1 → 0 ≤ e'.2.1 → 0 < e'.2.2 → seirField h g μ δ θ e' = 0 →
        e' = e) ∧
      GloballyStable (seirField h g μ δ θ) {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
        {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ 0 < x.2.1 + x.2.2} e := by
  obtain ⟨e, he1, he2, he3, he, huniq⟩ := seir_exists_endemic hinc hμ hδ hθ hR0
  exact ⟨e, he1, he2, he3, he, huniq, seir_endemic_lyapunovStable hinc hμ hθ he1 he2 he3 he,
    fun _ hx hD h0 => seir_endemic_tendsto hinc hμ hδ hθ he1 he2 he3 he hx hD h0.2.2.2⟩

end Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
