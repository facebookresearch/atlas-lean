/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.List.OfFn
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferDegreeBounds
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityStructuralIdentifiabilityIffInvariantFiber

/-!
# Structural identifiability from canonical LTI transfer coefficients

Time-domain indistinguishability is tested by the canonical numerator and
monic-denominator coefficients of the initial-condition and input transfers.
-/

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- **Transfer-function invariants are complete.** Let `n, k, p > 0`, let `Θ` be nonempty and
`τ > 0`, and let the admissible inputs be all inputs continuous on `[0, τ]`. For `θ, θ' ∈ Θ`,
the outputs agree on `[0, τ]` for every admissible input if and only if the invariant vectors
agree, `φ(θ') = φ(θ)`; hence the indistinguishable set `I(θ)` is the invariant fiber
`{θ' ∈ Θ | φ(θ') = φ(θ)}`. No minimality assumption is imposed: canonicalization cancels
pole-zero factors before comparison. Initial conditions, including known or parameter-dependent
ones, contribute through `V`. The hypotheses are those of the whole test: positive state, output
and parameter dimensions, a nonempty open parameter domain, a positive observation horizon `τ`,
and, when there are no inputs, an initial state that is not an equilibrium (`A(θ) x₀(θ) ≠ 0`)
for almost every parameter.

Source: J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint
arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (LTI structures, structural
identifiability, transfer matrices and the identifiability-testing proposition). -/
theorem_wanted transferInvariants_complete (n m k p : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p) (hΘ : S.Theta.Nonempty)
    (τ : ℝ) (hτ : 0 < τ)
    (heq : m = 0 → ∀ᵐ θ ∂(volume.restrict S.Theta),
      (S.A θ).mulVec (S.x0 θ) ≠ 0) :
    (∀ θ ∈ S.Theta, ∀ θ' ∈ S.Theta,
      SameOutput S τ θ θ' ↔ transferInvariants S θ' = transferInvariants S θ) ∧
    (∀ θ ∈ S.Theta, indistinguishableSet S τ θ = invariantFiber S θ)

end WantedExt.Biology.LtiTransferIdentifiabilityWanted
