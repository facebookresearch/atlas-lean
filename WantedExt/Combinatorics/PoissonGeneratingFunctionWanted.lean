/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted

def exponentialSeriesDomain (a : ℕ → ℂ) : Set ℂ :=
  {z | ∃ s : ℂ, Tendsto
    (fun n : ℕ => ∑ k ∈ Finset.range n, a k * z ^ k / (k.factorial : ℂ))
    atTop (𝓝 s)}

/-- **Poisson generating function of a sequence.** For a complex sequence `a`, the
Poisson generating function is the function `α` on the convergence domain of
`∑ₖ a k * z ^ k / k!` defined by `α(z) = exp(-z) * ∑ₖ a k * z ^ k / k!`.
Convergence and the sum are understood as the limit of partial sums in natural
index order, so conditionally convergent boundary points are included.

At a nonnegative real `λ` where the series converges absolutely, the same formula
is the Poisson-weighted average `∑ₖ (exp(-λ) * λ ^ k / k!) * a k`. The weights
are the masses at the natural numbers of `poissonProbMeasure λ`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*,
1st ed., Cambridge University Press, 2009, §VIII.5.3, definition and
interpretation immediately preceding equation (60), p. 572,
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def_wanted poissonGeneratingFunction (a : ℕ → ℂ) :
    {α : exponentialSeriesDomain a → ℂ //
      ∀ (z : exponentialSeriesDomain a) (s : ℂ),
        Tendsto
          (fun n : ℕ => ∑ k ∈ Finset.range n,
            a k * (z : ℂ) ^ k / (k.factorial : ℂ))
          atTop (𝓝 s) →
        α z = Complex.exp (-(z : ℂ)) * s}

end MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted
