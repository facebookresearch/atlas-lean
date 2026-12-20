/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Economics.FreeTradeEquilibriumWanted

open Filter MeasureTheory Topology
open scoped BigOperators

structure EquilibriumData (C : ℕ) where
  Q : Fin C → ℝ → ℝ
  w : Fin C → ℝ
  p : ℝ → ℝ

def IsInfinitesimalZeroProfit (S lambda w : ℝ) (Q p : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Ico 0 S,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      s + h ≤ S → (p (s + h) - p s) / h ≤ lambda * p s + w + ε) ∧
    ((∃ b : ℝ, s < b ∧ b ≤ S ∧ ∀ t ∈ Set.Ioc s b, 0 < Q t) →
      Tendsto (fun h : ℝ => (p (s + h) - p s) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (lambda * p s + w)))

/-- **Free trade equilibrium with sequential production.** Countries are indexed by `Fin C`
(in the order corresponding to countries `1, …, C`), where `C > 0`. Labor endowments `L c`
and the stage length `S` are positive. Mistake rates `lambda c` are positive and strictly
decreasing in the country index.

An equilibrium is a family of outputs `Q c`, wages `w c`, and world prices `p`, with outputs
nonnegative on `(0, S]`, nonnegative wages, and prices nonnegative and continuous on `[0, S]`.
Prices satisfy `p 0 = 0` and `p S = 1`. Outputs are Lebesgue interval integrable on `[0, S]`.
For every country, infinitesimal zero profit means that, for every `s ∈ [0, S)` and `ε > 0`,
all sufficiently small `h > 0` with `s + h ≤ S` satisfy
`(p (s + h) - p s) / h ≤ lambda c * p s + w c + ε`.
If `Q c` is positive throughout some `(s, b] ⊆ (s, S]`, this quotient tends to
`lambda c * p s + w c` as `h → 0+`.
Goods markets clear for `0 < s₁ ≤ s₂ ≤ S`:
`∑ c, Q c s₂ - ∑ c, Q c s₁ = -∫ s in s₁..s₂, ∑ c, lambda c * Q c s`.
Labor markets clear country by country: `∫ s in 0..S, Q c s = L c`.

This uses a right-hand first-order limit interpretation of the source's infinitesimal
inequality and conditional equality, rather than imposing its linear formula for finite
increments. The exact unit cost `(p s + w c * h) / (1 - lambda c * h)` has the same first-order
expansion at `h = 0`. Price continuity and output integrability are explicit analytic
conventions. Functions are total real functions restricted to the stated stage domains;
output values at zero and outside `(0, S]` do not affect these conditions. The firm-level
production law and positive-measure production-block assumption are model context, not
additional conditions on aggregate country outputs. The wanted value defines the predicate
on arbitrary data and does not select an equilibrium or assert its existence.

Source: A. Costinot, J. Vogel and S. Wang, "An elementary theory of global supply chains",
Review of Economic Studies 80(1):109–144 (2013), https://doi.org/10.1093/restud/rds023,
Section 2 and Section 3.1, Definition 1 and conditions (2)–(4). -/
def_wanted freeTradeEquilibrium (C : ℕ) (hC : 0 < C)
    (S : ℝ) (hS : 0 < S) (L lambda : Fin C → ℝ)
    (hL : ∀ c, 0 < L c) (hlambda : ∀ c, 0 < lambda c) (hlambda_order : StrictAnti lambda) :
    {isEquilibrium : EquilibriumData C → Prop // ∀ e : EquilibriumData C,
      isEquilibrium e ↔
        (∀ c, ∀ s ∈ Set.Ioc 0 S, 0 ≤ e.Q c s) ∧
        (∀ c, 0 ≤ e.w c) ∧
        (∀ s ∈ Set.Icc 0 S, 0 ≤ e.p s) ∧
        ContinuousOn e.p (Set.Icc 0 S) ∧
        e.p 0 = 0 ∧ e.p S = 1 ∧
        (∀ c, IntervalIntegrable (e.Q c) volume 0 S) ∧
        (∀ c, IsInfinitesimalZeroProfit S (lambda c) (e.w c) (e.Q c) e.p) ∧
        (∀ s₁ ∈ Set.Ioc 0 S, ∀ s₂ ∈ Set.Ioc 0 S, s₁ ≤ s₂ →
          (∑ c, e.Q c s₂) - (∑ c, e.Q c s₁) =
            -(∫ s in s₁..s₂, ∑ c, lambda c * e.Q c s)) ∧
        ∀ c, (∫ s in 0..S, e.Q c s) = L c}

end WantedExt.Economics.FreeTradeEquilibriumWanted
