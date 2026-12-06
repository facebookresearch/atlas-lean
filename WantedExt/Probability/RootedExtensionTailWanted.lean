/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.ExtensionScan
public import Batteries.Util.ProofWanted

/-!
# Refined Poisson-binomial upper tail and its positive-excess transform

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
Sections 2–3, https://doi.org/10.1214/12-EJS698. These are two analytic proof targets, not
axioms used to prove the graph bounds. No lower tail or matching lower bound is asserted.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open Filter Real
open ProbabilityTheory.PoissonBinomial (rate)
open scoped Topology

/-- The large-deviation branch of the refined finite-sum bound. For positive mean `l` and a
relative excess strictly above the switch, every integer cutoff at least `(1+t)l` satisfies
the indicated upper bound. This includes the rounded-up cutoff and is trivial beyond the
number of trials. At and below the switch the prefactor is one, so
`poissonBinomialTail_le_exp_neg_rate` suffices. An additive total-variation error bound does
not imply this multiplicative refinement. -/
theorem_wanted poissonBinomialTail_le_prefactor_mul_exp_neg_rate {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (hl : 0 < ∑ j, p j) (t : ℝ) (ht : switchPoint (∑ j, p j) < t)
    (n : ℕ) (hn : (1 + t) * (∑ j, p j) ≤ n) :
    poissonBinomialTail p n ≤ prefactor (∑ j, p j) t * exp (-rate (∑ j, p j) t)

/-- For each fixed positive mean, the *positive-excess* score is strictly increasing and
bijective from `(0,∞)` onto `(0,∞)`. Its ratio to `l t log t` tends to one at positive infinity.
No monotonicity is requested on negative excesses. -/
theorem_wanted strictMonoOn_and_bijOn_and_tendsto_score (l : ℝ) (hl : 0 < l) :
    StrictMonoOn (score l) (Set.Ioi 0) ∧ Set.BijOn (score l) (Set.Ioi 0) (Set.Ioi 0) ∧
      Tendsto (fun t => score l t / (l * t * log t)) atTop (𝓝 1)

end ProbabilityTheory.RootedExtension
