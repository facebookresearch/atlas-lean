/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Labor.DirectedSearchMarket
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr

/-!
# Profit as a function of the queue in one application tier

The reduced objective extends to the whole queue ray. This does not require every
queue on that ray to be realized by a wage in the support of the market.
-/

@[expose] public section

open Set

namespace WantedExt.Economics.DirectedSearchMarketWanted

/-- Fix fallback and target utilities `0 ≤ u₀ < u₁ < 1` and a positive retention
probability `r` independent of the wage. For a nonnegative queue `l` the offer chance
is `p(l) = (1 - exp(-l))/l`, with `p(0) = 1`. Whenever a real wage `w` delivers
`p(l) w + (1 - p(l)) u₀ = u₁`, profit `r (1 - exp(-l)) (1 - w)` equals
`F(l) = r ((1 - exp(-l)) (1 - u₀) - (u₁ - u₀) l)`. In any directed search market
with positive worker mass and at least one application per worker, this gives the
market profit at every posted wage delivering that utility with retention `r`.

For any nonnegative lower queue `a`, in particular the queue at the tier's lowest
wage, `F` is strictly concave on `[a, ∞)` with derivative
`r (exp(-l) (1 - u₀) - (u₁ - u₀))` there. At `l > a`, maximizing on this ray is
equivalent to the first-order condition `u₁ - u₀ = exp(-l) (1 - u₀)`. The lower
endpoint is not required to satisfy the stationary equation.

Source: [M. Galenianos and P. Kircher, *Directed search with multiple job applications*
(§2, (1)–(4); §3.2, (11)–(14), (17)–(19); §4.2, (22)–(24))][galenianosKircher2009accepted].
The source does not prove the single lower-ray formulation for arbitrary tiers:
(14) uses a lower bound, (19) an upper bound and (23) a wage interval. -/
theorem_wanted bestWageForApplicationTier (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Ico (0 : ℝ) 1)
    (h₁ : u₁ ∈ Ioo u₀ 1) (r : unitInterval) (hr : 0 < (r : ℝ)) :
    let p := fun l : ℝ => if l = 0 then 1 else (1 - Real.exp (-l)) / l
    let F := fun l : ℝ => (r : ℝ) * ((1 - Real.exp (-l)) * (1 - u₀) - (u₁ - u₀) * l)
    (∀ l : ℝ, 0 ≤ l → ∀ w : ℝ, p l * w + (1 - p l) * u₀ = u₁ →
      (r : ℝ) * (1 - Real.exp (-l)) * (1 - w) = F l) ∧
    (∀ (b : ℝ) (hb : 0 < b) (N : ℕ) (hN : 1 ≤ N) (market : (DirectedSearchMarket b hb N hN).1),
      let M : MarketData N := market.1
      ∀ w ∈ postedWages N M, (M.p w : ℝ) * (w : ℝ) + (1 - (M.p w : ℝ)) * u₀ = u₁ →
        1 - (M.psi w : ℝ) = (r : ℝ) → M.profit w = F (M.queue w : ℝ)) ∧
    ∀ a : ℝ, 0 ≤ a →
      StrictConcaveOn ℝ (Ici a) F ∧
      (∀ l ∈ Ici a, HasDerivAt F ((r : ℝ) * (Real.exp (-l) * (1 - u₀) - (u₁ - u₀))) l) ∧
      ∀ l : ℝ, a < l → (IsMaxOn F (Ici a) l ↔ u₁ - u₀ = Real.exp (-l) * (1 - u₀))

end WantedExt.Economics.DirectedSearchMarketWanted
