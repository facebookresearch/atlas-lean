/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.BranchingProcess.FellerAncestorSampling
public import MathlibExt.Probability.BranchingProcess.FellerDiffusion

/-!
# The fixed-count Feller ancestor sampling law

Only the sampling clause of Burden and Griffiths' Poisson–gamma description is stated here.
The Poisson–Erlang transition kernel and the no-cut mass and founder marginals already live in
`FellerDiffusion` and `FellerGenealogy`. The statement does not assert a process convergence
theorem or condition on an event of probability zero.
-/

@[expose] public section

namespace MathlibExt.Probability.FellerGenealogy

open MeasureTheory
open MathlibExt.Probability.FellerBranchingDiffusion (erlang)
open scoped ENNReal NNReal

/-- **Ancestor sampling at a fixed positive population ancestor count.** Conditional on `l + 1`
population ancestors, the terminal family masses are independent exponentials of a common
positive rate `θ`. Given those masses, draw the `n > 0` sample labels independently with weights
proportional to the family masses. The joint mass of the event "`k` families represented and
terminal mass in `B`", for a measurable set `B` and `1 ≤ k ≤ l + 1`, is the product of the
closed count probability in equation (7) and the Erlang mass of `B`. In particular, the count
law does not depend on the terminal mass or the common rate. The conditional family model
has no initial-mass parameter; initial mass enters the separate Poisson ancestor count law.

Source: C. J. Burden and R. C. Griffiths, *The Feller diffusion conditioned on a single ancestral
founder*, <https://arxiv.org/abs/2504.19428v3>, §2.3, Lemma 1 and equation (7); see also their
*Coalescence and sampling distributions for Feller diffusions*, <https://arxiv.org/abs/2210.12894>,
Lemma 1 for the independent exponential families and the Dirichlet–multinomial argument. -/
public theorem_wanted lintegral_sampledAncestorCountWeight_eq {l n k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hn : 0 < n) (hk : 1 ≤ k) (hkl : k ≤ l + 1)
    (B : Set ℝ≥0) (hB : MeasurableSet B) :
    (∫⁻ mass in (totalFamilyMass (l := l)) ⁻¹' B,
      sampledAncestorCountWeight mass n k ∂(Measure.pi fun _ : Fin (l + 1) => erlang 1 θ)) =
      ENNReal.ofReal (fellerAncestorCountProbability (l + 1) n k) * erlang (l + 1) θ B

end MathlibExt.Probability.FellerGenealogy
