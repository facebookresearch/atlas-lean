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

/-!
# Structural identifiability from canonical LTI transfer coefficients

Time-domain indistinguishability is tested by the canonical numerator and
monic-denominator coefficients of the initial-condition and input transfers.
-/

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- Admissible inputs on the observation interval `[0, τ]`: the inputs `u : ℝ → ℝᵐ` continuous on
`[0, τ]`. -/
def AdmissibleInput {m : ℕ} (τ : ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 τ)

/-- The time-domain LTI response
`y(t) = C(θ) e^{t A(θ)} x₀(θ) + ∫₀ᵗ C(θ) e^{(t - r) A(θ)} B(θ) u(r) dr`, the initial-condition
response plus the input convolution. -/
noncomputable def output {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin k → ℝ :=
  (S.C θ).mulVec ((NormedSpace.exp (t • S.A θ)).mulVec (S.x0 θ)) +
    ∫ r in (0)..t,
      (S.C θ).mulVec
        ((NormedSpace.exp ((t - r) • S.A θ)).mulVec ((S.B θ).mulVec (u r)))

/-- Equality of output trajectories on `[0, τ]` for every admissible input. -/
def SameOutput {n m k p : ℕ} (S : LTIStructure n m k p) (τ : ℝ)
    (θ θ' : Fin p → ℝ) : Prop :=
  ∀ u : ℝ → Fin m → ℝ, AdmissibleInput τ u →
    ∀ t ∈ Set.Icc 0 τ, output S θ' u t = output S θ u t

/-- The indistinguishable set
`I(θ) = {θ' ∈ Θ | y(t, u; θ') = y(t, u; θ) for every admissible u and every t ∈ [0, τ]}`. -/
def indistinguishableSet {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | SameOutput S τ θ θ'}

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

/-- A fixed block of canonical coefficients of `f`: the coefficients of degrees `0, …, n` of the
numerator `RatFunc.num f`, then those of degrees `0, …, n` of the monic denominator
`RatFunc.denom f` (`f` in lowest terms); coefficients of degree above `n` are not recorded. -/
noncomputable def canonicalCoefficients (n : ℕ) (f : RatFunc ℝ) : List ℝ :=
  List.ofFn (fun d : Fin (n + 1) => f.num.coeff d) ++
    List.ofFn (fun d : Fin (n + 1) => f.denom.coeff d)

/-- The invariant vector `φ(θ)`: the canonical-coefficient blocks of the entries of `V` in output
order, followed by those of the entries of `W` in output-then-input order. -/
noncomputable def transferInvariants {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : List ℝ :=
  (List.ofFn (fun i : Fin k => canonicalCoefficients n (transferV S θ i))).flatten ++
    (List.ofFn (fun i : Fin k =>
      (List.ofFn (fun j : Fin m =>
        canonicalCoefficients n (transferW S θ i j))).flatten)).flatten

/-- The invariant fiber `{θ' ∈ Θ | φ(θ') = φ(θ)}`, the solution set of the canonical-coefficient
test equations in `Θ`. -/
noncomputable def invariantFiber {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | transferInvariants S θ' = transferInvariants S θ}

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
