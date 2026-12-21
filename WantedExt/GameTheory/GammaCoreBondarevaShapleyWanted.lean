/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ApproximateCore

@[expose] public section

open MathlibExt.GameTheory.ShapleyValue

namespace MathlibExt.GameTheory.ApproximateCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bondareva–Shapley characterization of the `γ`-core.** For a normalized real cost game `c`
on a finite player type and every real `γ`, the `γ`-core of `c` is nonempty exactly when every
balanced family of weights `w` has weighted cost `∑ S, w S * c(S)` at least `γ * c(N)`, where `N`
is the grand coalition. At `γ = 1` this is `exists_costCore_iff`.

Source: K. Jain and M. Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
University Press (2007), §15.2.2, Theorem 15.8, p. 389, which states this for `γ ≤ 1`. The source
does not prove the case `γ > 1`. -/
theorem_wanted exists_isGammaCore_iff (c : CoopGame ι) (γ : ℝ) :
    (∃ α : ι → ℝ, IsGammaCore c γ α) ↔
      ∀ w : Finset ι → ℝ, IsBalancedWeights w →
        γ * c.charFun Set.univ ≤ ∑ S, w S * c.charFun ↑S

/-- **The best approximate-core factor is the cover optimum over the grand-coalition cost.** Let
`c` be a normalized real cost game on a finite player type whose grand coalition `N` has positive
cost, and let `v` be the least weighted cost `∑ S, w S * c(S)` over balanced weights `w`, the
optimum of the linear program (15.2). Then `v / c(N)` is the largest real `γ` for which the
`γ`-core of `c` is nonempty.

Source: K. Jain and M. Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
University Press (2007), §15.2.2, Theorem 15.8 and the remark after it that, by linear
programming duality, the `γ`-core is nonempty exactly when the optimum of (15.2) is at least
`γ` times the cost of the grand coalition, p. 389. The source states the ratio only for
subadditive costs, as the integrality gap in Corollary 15.9, p. 389. -/
theorem_wanted isGreatest_exists_isGammaCore (c : CoopGame ι) (hc : 0 < c.charFun Set.univ)
    {v : ℝ} (hv : IsLeast {t | ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧
      t = ∑ S, w S * c.charFun ↑S} v) :
    IsGreatest {γ : ℝ | ∃ α : ι → ℝ, IsGammaCore c γ α} (v / c.charFun Set.univ)

end MathlibExt.GameTheory.ApproximateCore
