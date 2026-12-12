/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.FeedbackLinearizableUniversality

/-!
# Parallel leaky integrators are feedback linearizable

The rate-model circuit of `n` leaky integrators driven by one input, with pairwise distinct
decay rates and nonzero input weights, is globally feedback equivalent to a single chain of `n`
integrators, in the sense of
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.IsFeedbackLinearizable`.
-/

@[expose] public section

namespace WantedExt.Biology.ParallelLeakyIntegratorsWanted

open WantedExt.Biology.FeedbackLinearizableUniversalityWanted

/-- **Parallel leaky integrators with distinct time constants are feedback linearizable.** Let
`n ≥ 1`, let the decay rates `lam i` be positive and pairwise distinct and let the input weights
`b i` be nonzero. The single-input rate-model circuit `x_i' = -λ_i x_i + b_i v`,
`i = 1, …, n`, on `ℝⁿ`, written in the coordinates `State 1 (fun _ => n)` with drift
`f x = -Λ x` and the constant input field `g = b`, is globally feedback linearizable in the
sense of `IsFeedbackLinearizable`: there are a smooth diffeomorphism `T` of `ℝⁿ` with smooth
inverse and smooth feedbacks `α` and `β`, with `β x` bijective, that carry the system to a chain
of `n` integrators (Sontag, Definition 5.3.1). The Lie-bracket criterion for global feedback
linearizability (Sontag, Proposition 5.3.9) is not formalized here. The positivity of the decay
rates is a hypothesis of the source's rate model; the linearizability needs only their
distinctness.

Sources: W. Maass, P. Joshi and E. D. Sontag, "Computational aspects of feedback in neural
circuits", PLoS Computational Biology 3 (2007), e165, Methods ("Lie brackets", "A
characterization of $S_n$ via Lie brackets", Theorem 4, "Application to neural network
equations"), https://doi.org/10.1371/journal.pcbi.0020165; E. D. Sontag, *Mathematical Control
Theory*, 2nd ed., Springer (1998), Definition 5.3.1 and Proposition 5.3.9. -/
public theorem_wanted parallelLeakyIntegrators_isFeedbackLinearizable
    (n : ℕ) (hn : 0 < n) (lam b : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (hdistinct : Function.Injective lam) (hb : ∀ i, b i ≠ 0) :
    IsFeedbackLinearizable 1 (fun _ => n)
      (fun x i j => -(lam j * x i j)) (fun _ _ _ j => b j)

end WantedExt.Biology.ParallelLeakyIntegratorsWanted
