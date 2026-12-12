/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Domains.Biology.CancerGenomics.VirusLyticAggressiveness

@[expose] public section

namespace WantedExt.Biology.VirusHealthyTakeoverWanted

open MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal NNReal

/-- Healthy-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate $x + (1 + \lambda) y$, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero healthy cells is
absorbing for the virus model, so for the non-explosive model with finite offspring means this
is the event $T_X < \infty$ where $T_X = \inf\{t \ge 0 : X(t) = 0\}$. -/
noncomputable def healthyExtinctionProbability (lambda : ℝ≥0)
    (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (s₀ : ℕ × ℕ) : ℝ :=
  (JumpHold.inputMeasure P).real {ω | ∃ n : ℕ,
    (JumpHold.path (fun s : ℕ × ℕ =>
      max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))) s₀ ω (n : ℝ)).1 = 0}

/-- The Malthusian parameter $\alpha = E(\xi) - 1$ of the healthy population in the absence of
virus, where $\xi \sim p$ is the offspring law. Under the finite-mean hypothesis this is the
expected offspring count minus one. -/
noncomputable def malthusianAlpha (p : PMF ℕ) : ℝ :=
  (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal - 1

/-- **Takeover of healthy cells by a lytic–lysogenic virus.** In the healthy/infected cell
process of the lysis–lysogeny branching model, with reproduction law `p`, burst law `γ` and
lytic aggressiveness `lambda`, suppose that `p 0 > 0` or `lambda > 0`, and that the process
starts from `x₀ ≥ 1` healthy and `y₀ ≥ 1` infected cells. Then the healthy population vanishes
in finite time almost surely if and only if the healthy branching is at most critical
(`α ≤ 0`) or every lysis infects at least one healthy cell (`γ 0 = 0`).

The kernel is specified by the transition rates of Section 2.1 (reused from
`VirusLyticAggressivenessWanted.IsVirusKernel`); finite offspring means ensure non-explosion,
and absorption of the healthy population at zero makes integer-time extinction the event
`T_X < ∞`. The finite-mean and `p 1 ≠ 1` hypotheses are the source's standing assumptions
from Section 2.1.

Source: J. E. Björnberg, T. Britton, E. I. Broman and E. Natan,
"A stochastic model for virus growth in a cell population", arXiv:1112.4694 (2011),
Proposition 3.2 and the Malthusian parameters in Section 3,
https://doi.org/10.48550/arXiv.1112.4694. -/
theorem_wanted healthyExtinctionProbability_iff
    (p γ : PMF ℕ)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hp_one : p 1 ≠ 1)
    (x₀ y₀ : ℕ) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (lambda : ℝ≥0)
    (hlytic : 0 < p 0 ∨ 0 < lambda)
    (P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP : VirusLyticAggressivenessWanted.IsVirusKernel p γ lambda P) :
    healthyExtinctionProbability lambda P (x₀, y₀) = 1 ↔
      malthusianAlpha p ≤ 0 ∨ γ 0 = 0

end WantedExt.Biology.VirusHealthyTakeoverWanted
