/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.AspirationDynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.AspirationIndependentSigmaRuleWanted

open Domains.Biology.Ecology.AspirationDynamics

/-- Stationary average abundance of strategy `A`, using the unique stationary probability
vector supplied by `averageAbundance_eq_half`. -/
noncomputable def stationaryAverageAbundance {N : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree (d - 1)) (a b : ℕ → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (β : ℝ) : ℝ :=
  averageAbundance (Classical.choose
    (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists)

/-- **Aspiration-independent sigma rule.** For a finite nonempty population on a regular
network of degree `d - 1`, with positive game size `d`, differentiable decision functions
`g i` satisfying `0 < g i x < 1` and `0 < deriv (g i) x` on the real line, there is a
nonzero vector of `d` coefficients depending only on the population, network and
decision functions. For every payoff pair `a, b` and every aspiration profile `e`, the
first-order change of the stationary average abundance at zero selection is
`∑ k : Fin d, σ k * (a k - b (d - 1 - k))`.

If this sum is positive, the average abundance of `A` exceeds `1/2` for all sufficiently
small positive selection intensities. Replacing arbitrary personal aspirations by any
homogeneous level gives the same derivative and hence the same first-order selection
criterion. A zero sum makes no claim about higher-order effects. The finite nonempty
population and positive game size make the source's population and game conventions explicit.

Source: B. Wu and L. Zhou, "Individualised aspiration dynamics: Calculation by proofs",
PLoS Computational Biology 14(9) (2018), e1006035, Lemmas 1–2, Theorem 1 and Eqs. (1)–(9),
https://doi.org/10.1371/journal.pcbi.1006035. -/
public theorem_wanted aspiration_independent_sigma_rule {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree (d - 1)) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1)
    (hg_diff : ∀ i, Differentiable ℝ (g i))
    (hg_deriv : ∀ i x, 0 < deriv (g i) x) :
    ∃ σ : Fin d → ℝ, σ ≠ 0 ∧ ∀ a b : ℕ → ℝ,
      (∀ e : Fin N → ℝ,
        HasDerivAt (stationaryAverageAbundance hN G hG a b e g hg)
          (∑ k : Fin d, σ k * (a k.val - b (d - 1 - k.val))) 0) ∧
      ((0 < ∑ k : Fin d, σ k * (a k.val - b (d - 1 - k.val))) →
        ∀ e : Fin N → ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε →
          1 / 2 < stationaryAverageAbundance hN G hG a b e g hg β) ∧
      ∀ (e : Fin N → ℝ) (E : ℝ),
        deriv (stationaryAverageAbundance hN G hG a b e g hg) 0 =
          deriv (stationaryAverageAbundance hN G hG a b (fun _ => E) g hg) 0

end WantedExt.Biology.AspirationIndependentSigmaRuleWanted
