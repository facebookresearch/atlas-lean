/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.HadamardProductCircleBoundWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Kraetzer's conjecture

The integral means spectrum of a conformal map of the unit disk measures how fast the integral
means of `|f'|^t` on circles of radius `r` grow as `r → 1⁻`. Kraetzer's conjecture asserts that
the universal spectrum of bounded normalized univalent maps is `t² / 4` for `-2 ≤ t ≤ 2`.

## References

* [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)][bertilsson1999brennan]
-/

@[expose] public section

open Filter Real Topology Asymptotics
open MathlibExt.Analysis.HadamardProductCircleBoundWanted

namespace MathlibExt.Analysis.KraetzerConjectureWanted

/-- **Integral means of a derivative.** For `f : ℂ → ℂ` and real `t`, `r`,
$$I_f(t, r) = \frac{1}{2\pi} \int_{-\pi}^{\pi} |f'(re^{i\theta})|^t \, d\theta,$$
with the real power and `f'` the complex derivative `deriv f`. It is used for `0 < r < 1`.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan], where the integral means of `|f'|^t` over `|z| = r` are defined;
Bertilsson integrates against `dθ` without the factor `1 / (2π)`. -/
noncomputable def integralMean (f : ℂ → ℂ) (t r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ t

/-- **Integral means growth exponent.** For `f : ℂ → ℂ` and real `t`, `β_f(t)` is the infimum,
in the extended reals, of the real `β` such that `I_f(t, r) = O((1 - r)^{-β})` as `r → 1⁻`
(`+∞` when there is no such `β`).

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]. -/
noncomputable def growthExponent (f : ℂ → ℂ) (t : ℝ) : EReal :=
  ⨅ (β : ℝ) (_ : (fun r => integralMean f t r) =O[𝓝[<] 1] fun r => (1 - r) ^ (-β)),
    (β : EReal)

/-- **Universal integral means spectrum for bounded maps.** For real `t`, `B_b(t)` is the
supremum, in the extended reals, of `β_f(t)` over the maps `f` of the class `S` of normalized
univalent functions on the unit disk (`ClassS`) whose image of the open unit disk is bounded.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]: "Let $B_b(t)$ be the universal integral means spectrum for bounded
conformal maps, with an analogous definition as $B(t)$", where `B(t)` is the infimum of the `β`
with the growth bound for all `f ∈ S`. The source uses one exponent `β` for all such `f`; this
definition takes the supremum of the `β_f(t)`. -/
noncomputable def boundedSpectrum (t : ℝ) : EReal :=
  ⨆ (S : ClassS) (_ : Bornology.IsBounded (S.f '' Metric.ball (0 : ℂ) 1)), growthExponent S.f t

/-- **Kraetzer's conjecture.** The proposition that the universal integral means spectrum for
bounded normalized univalent maps of the unit disk is `B_b(t) = t² / 4` for every real `t` with
`-2 ≤ t ≤ 2`.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan], which reports that Kraetzer's computer experiments "led Kraetzer to
conjecture that $B_b(t) = t^2/4$ for $-2 \le t \le 2$" (P. Kraetzer, *Complex Variables* 31
(1996), 305–309). This is a definition of the statement, not an assertion of it. -/
def kraetzerConjecture : Prop :=
  ∀ t : ℝ, -2 ≤ t → t ≤ 2 → boundedSpectrum t = ((t ^ 2 / 4 : ℝ) : EReal)

/-- **Kraetzer's conjecture, as a target statement.** For every real `t` with `-2 ≤ t ≤ 2`, the
universal integral means spectrum for bounded normalized univalent maps of the unit disk is
`B_b(t) = t² / 4`. The name records the target statement, not its status; Bertilsson (1999, §1.1)
records it as a conjecture.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]. -/
public theorem_wanted kraetzerConjecture_holds : kraetzerConjecture

end MathlibExt.Analysis.KraetzerConjectureWanted
