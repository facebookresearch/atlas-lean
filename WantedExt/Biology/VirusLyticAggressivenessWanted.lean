/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold

@[expose] public section

namespace WantedExt.Biology.VirusLyticAggressivenessWanted

open MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal NNReal

/-- The combined rate of all healthy reproduction, infected reproduction, and lysis events
from `s` to `z`. Events with the same destination, including self-loops, are added.
The two coordinates count healthy and infected cells, respectively. -/
noncomputable def eventRate (p γ : PMF ℕ) (lambda : ℝ≥0) (s z : ℕ × ℕ) : ℝ≥0∞ :=
  (∑' k : ℕ, if z = (s.1 + k - 1, s.2) then (s.1 : ℝ≥0∞) * p k else 0) +
  (∑' k : ℕ, if 1 ≤ k ∧ z = (s.1, s.2 + k - 1)
    then (s.2 : ℝ≥0∞) * p k else 0) +
  (∑' k : ℕ, if z = (s.1 - min s.1 k, s.2 - 1 + min s.1 k)
    then (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k else 0)

/-- The event-step kernel of the virus model. The total event rate is `x + (1 + lambda) y`;
at `(0, 0)` the kernel stays put. The normalization counts self-loop events as well as
departures, so repeated destinations are aggregated before taking probabilities. -/
def IsVirusKernel (p γ : PMF ℕ) (lambda : ℝ≥0) (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) : Prop :=
  ∀ s, if s = (0, 0) then P s = PMF.pure s else
    ∀ z, P s z = eventRate p γ lambda s z /
      ((s.1 : ℝ≥0∞) + (1 + (lambda : ℝ≥0∞)) * (s.2 : ℝ≥0∞))

/-- Infected-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate `x + (1 + lambda) y`, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero infected cells is
absorbing, so this is equivalent to `Y(t) → 0` for the non-explosive virus model with finite
offspring means. -/
noncomputable def extinctionProbability (lambda : ℝ≥0) (P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (s₀ : ℕ × ℕ) : ℝ :=
  (JumpHold.inputMeasure P).real {ω | ∃ n : ℕ,
    (JumpHold.path (fun s : ℕ × ℕ =>
      max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))) s₀ ω (n : ℝ)).2 = 0}

/-- **Extinction increases with lytic aggressiveness.** For a common reproduction law `p`
with finite mean and `p 1 ≠ 1`, finite-mean burst laws `γ₁`, `γ₂` assigning no mass to zero,
and positive common initial healthy and infected populations, extinction probability is
nondecreasing when both aggressiveness and the burst law increase. Burst laws are compared
by all tail probabilities. In particular, for `γ₁`, zero aggressiveness maximizes the
long-run survival probability `1 - η` among all nonnegative aggressiveness values.

The kernels are specified by the transition rates of Section 2.1; their jump-and-hold
construction counts self-loop events. Finite means ensure non-explosion, and absorption of
the infected population at zero makes integer-time extinction the event `Y(t) → 0`.

Source: J. E. Björnberg, T. Britton, E. I. Broman and E. Natan,
"A stochastic model for virus growth in a cell population", arXiv:1112.4694 (2011),
Section 2.1 and Theorem 1.1, https://doi.org/10.48550/arXiv.1112.4694. -/
theorem_wanted extinctionProbability_mono
    (p γ₁ γ₂ : PMF ℕ)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ₁_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ₁ k) < ⊤)
    (hγ₂_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ₂ k) < ⊤)
    (hp_one : p 1 ≠ 1) (hγ₁_zero : γ₁ 0 = 0) (hγ₂_zero : γ₂ 0 = 0)
    (x₀ y₀ : ℕ) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (lambda₁ lambda₂ : ℝ≥0) (hlambda : lambda₁ ≤ lambda₂)
    (hγ : ∀ k : ℕ, (∑' j : ℕ, if k ≤ j then γ₁ j else 0) ≤
      ∑' j : ℕ, if k ≤ j then γ₂ j else 0)
    (P₁ P₂ : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP₁ : IsVirusKernel p γ₁ lambda₁ P₁) (hP₂ : IsVirusKernel p γ₂ lambda₂ P₂) :
    extinctionProbability lambda₁ P₁ (x₀, y₀) ≤ extinctionProbability lambda₂ P₂ (x₀, y₀) ∧
      ∀ (lambda : ℝ≥0) (P₀ Plambda : (ℕ × ℕ) → PMF (ℕ × ℕ)),
        IsVirusKernel p γ₁ 0 P₀ → IsVirusKernel p γ₁ lambda Plambda →
          1 - extinctionProbability lambda Plambda (x₀, y₀) ≤
            1 - extinctionProbability 0 P₀ (x₀, y₀)

end WantedExt.Biology.VirusLyticAggressivenessWanted
