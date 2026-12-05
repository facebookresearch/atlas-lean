/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fisher's reproductive value: total reproductive value grows exactly like `e^{rt}`

In a continuously age-structured population with survival `l` (`l(0) = 1`, `l' = -μ l` for the
mortality rate `μ`), fecundity `b ≥ 0` vanishing after the last reproductive age `ω`, and
intrinsic rate `r` (the root of `∫ e^{-rx} l(x) b(x) dx = 1`), Fisher defined the reproductive
value `v(x) = (e^{rx} / l(x)) ∫_x^∞ e^{-ry} l(y) b(y) dy`. Then `v(0) = 1` and
`v'(x) = (μ(x) + r) v(x) - b(x) v(0)`. If the density `n(x, t)` of individuals of age `x` at
time `t` solves the McKendrick–von Foerster equation `∂_t n + ∂_x n = -μ n` with births
`n(0, t) = ∫ b(x) n(x, t) dx`, the total reproductive value `V(t) = ∫ n(x, t) v(x) dx` satisfies
`V(t) = V(0) e^{rt}` for every such solution `n` (satisfying continuity and the birth boundary
condition `n(0, 0) = ∫ b(x) n(x, 0) dx`).

The equation is used in characteristic form (`s ↦ n(x + s, t + s)` has derivative
`-μ(x) n(x, t)` at `s = 0`), which needs only continuity of `n`. Since `v` vanishes after `ω`,
all integrals run over the reproductive ages `[0, ω]`. Reproductive value appears in
`Domains.Biology.Demography.Leslie` only as the left eigenvector of a Leslie matrix.

Sources: R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press (1930),
ch. II, "Reproductive value", pp. 27–30.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.FisherReproductiveValue

@[expose] public section

namespace WantedExt.Biology.Ecology.FisherReproductiveValueWanted

open MeasureTheory Set Real
open Domains.Biology.Ecology.FisherReproductiveValue (IsLifeTable reproductiveValue)




/-- **Fisher's theorem on total reproductive value** (Fisher 1930, ch. II). Under the continuous
life-table assumptions `IsLifeTable l μ b ω r`, let `n(x, t)` be continuous on `[0, ∞) × [0, ∞)`,
solve `∂_t n + ∂_x n = -μ n` in characteristic form, and satisfy the birth condition
`n(0, t) = ∫_0^ω b(x) n(x, t) dx`. Then for every `t ≥ 0`,
`∫_0^ω n(x, t) v(x) dx = e^{rt} ∫_0^ω n(x, 0) v(x) dx` for every such solution `n` (note that
continuity and the birth condition at `t = 0` require `n(0, 0) = ∫_0^ω b(x) n(x, 0) dx`).

Source: Fisher (1930), ch. II, "Reproductive value", pp. 27–30. -/
public theorem_wanted totalReproductiveValue_eq {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x =
      exp (r * t) * ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x

end WantedExt.Biology.Ecology.FisherReproductiveValueWanted
