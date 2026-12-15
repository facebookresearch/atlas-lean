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
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferInvariants

/-!
# Structural identifiability from canonical LTI transfer coefficients

Time-domain indistinguishability is tested by the canonical numerator and
monic-denominator coefficients of the initial-condition and input transfers.
-/

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- Structural global identifiability: singleton indistinguishability sets
for almost every parameter in `Θ`. -/
def StructGloballyIdentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), indistinguishableSet S τ θ = {θ}

/-- Structural local identifiability: countable indistinguishability sets
for almost every parameter in `Θ`. -/
def StructLocallyIdentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), (indistinguishableSet S τ θ).Countable

/-- Structural unidentifiability: uncountable indistinguishability sets
for almost every parameter in `Θ`. -/
def StructUnidentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), ¬ (indistinguishableSet S τ θ).Countable

/-- **Transfer-function criteria for structural identifiability.** Let `n, k, p > 0`, let `Θ` be
nonempty and `τ > 0`. The structure is structurally globally identifiable iff the invariant
fiber of almost every `θ ∈ Θ` is `{θ}`; structurally locally identifiable (countable
indistinguishable sets almost everywhere) iff almost every invariant fiber is countable; and
structurally unidentifiable (uncountable indistinguishable sets almost everywhere) iff almost
every invariant fiber is uncountable. SLI does not exclude SGI, and no exhaustive trichotomy is
asserted. The hypotheses are those of the whole test: positive state, output and parameter
dimensions, a nonempty open parameter domain, a positive observation horizon `τ`, and, when
there are no inputs, an initial state that is not an equilibrium (`A(θ) x₀(θ) ≠ 0`) for almost
every parameter.

Source: J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint
arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (structural identifiability
definition and the identifiability-testing proposition). -/
theorem_wanted structuralIdentifiability_iff_invariantFiber (n m k p : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p) (hΘ : S.Theta.Nonempty)
    (τ : ℝ) (hτ : 0 < τ)
    (heq : m = 0 → ∀ᵐ θ ∂(volume.restrict S.Theta),
      (S.A θ).mulVec (S.x0 θ) ≠ 0) :
    (StructGloballyIdentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), invariantFiber S θ = {θ}) ∧
    (StructLocallyIdentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), (invariantFiber S θ).Countable) ∧
    (StructUnidentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), ¬ (invariantFiber S θ).Countable)

end WantedExt.Biology.LtiTransferIdentifiabilityWanted
