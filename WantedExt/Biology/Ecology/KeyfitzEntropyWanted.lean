/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Keyfitz's life-table entropy: `d e₀ / dδ = -H e₀` for a proportional change in mortality

For a mortality rate `μ ≥ 0` on `[0, ∞)`, survival is `l(x) = exp(-∫_0^x μ)` and life
expectancy at birth is `e₀ = ∫_0^∞ l`. Changing every age-specific rate by the same factor,
`μ* = (1 + δ) μ`, gives `l* = l^{1+δ}`. Keyfitz (1977) expanded `e₀*` to first order:
`e₀*/e₀ = 1 - δ H`, with the life-table entropy `H = -∫_0^∞ l ln l / ∫_0^∞ l`. The exact form
recorded here is that `δ ↦ e₀(δ)` is differentiable at `0` with derivative `∫_0^∞ l ln l`,
which is `-H e₀`. As in Fernandez and Beltrán-Sánchez (2015, §2.1), integrals run over
`[0, ∞)`. A mortality rate bounded below by a positive constant beyond some age makes `l` decay
exponentially, which keeps `∫_0^∞ l^{1+δ}` finite for `δ` near `0`.

`Domains.Biology.Demography.LifeTable` lists life expectancy as not covered.

Sources: N. Keyfitz, "What difference would it make if cancer were eradicated? An examination
of the Taeuber paradox", Demography 14 (1977) 411–418, pp. 412–413; O. E. Fernandez and
H. Beltrán-Sánchez, "The entropy of the life table: A reappraisal", Theor. Popul. Biol. 104
(2015) 26–45, §2.1, eqs. (2.1)–(2.4), and §2.5, eq. (2.13).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Ecology.KeyfitzEntropy

@[expose] public section

namespace WantedExt.Biology.Ecology.KeyfitzEntropyWanted

open MeasureTheory Real


end WantedExt.Biology.Ecology.KeyfitzEntropyWanted
