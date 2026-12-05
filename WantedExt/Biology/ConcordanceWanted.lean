/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Concordance and injectivity under weakly monotonic kinetics

Reaction endpoints are nonnegative real vectors, and kinetic rates need no
continuity or differentiability assumptions.
-/

@[expose] public section

namespace WantedExt.Biology.ConcordanceWanted

open scoped NNReal

/-- The real span of the reaction vectors for nonnegative real complexes. -/
def stoichiometricSubspace {Species Reaction : Type*}
    (src prod : Reaction → Species → ℝ≥0) : Submodule ℝ (Species → ℝ) :=
  Submodule.span ℝ (Set.range fun r s => (prod r s : ℝ) - (src r s : ℝ))

/-- The coefficient map `L α = ∑ r, α r • (prod r - src r)`, valued in the ambient
species space; its image lies in the stoichiometric subspace. -/
noncomputable def coefficientMap {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) (α : Reaction → ℝ) : Species → ℝ :=
  fun s => ∑ r, α r * ((prod r s : ℝ) - (src r s : ℝ))

/-- Concordance excludes a nonzero stoichiometric vector and a kernel vector with
the reactant sign patterns of Shinar–Feinberg, Definition 4.1. -/
def IsConcordant {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) : Prop :=
  ¬ ∃ (α : Reaction → ℝ) (σ : Species → ℝ),
    coefficientMap src prod α = 0 ∧ σ ∈ stoichiometricSubspace src prod ∧ σ ≠ 0 ∧
    (∀ r, α r ≠ 0 → ∃ s ∈ Function.support (src r),
      Real.sign (σ s) = Real.sign (α r)) ∧
    (∀ r, α r = 0 →
      (∀ s ∈ Function.support (src r), σ s = 0) ∨
      ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
        Real.sign (σ s) = -Real.sign (σ t) ∧ Real.sign (σ s) ≠ 0)

/-- Nonnegative rates are positive exactly when every reactant species is present. -/
def IsKinetics {Species Reaction : Type*} (src : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  ∀ r c, 0 < K r c ↔ Function.support (src r) ⊆ Function.support c

/-- Weak monotonicity includes the equal-rate alternative and is imposed only when
every reactant is present in both compositions (Shinar–Feinberg, Definition 4.5). -/
def IsWeaklyMonotonic {Species Reaction : Type*} (src : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  IsKinetics src K ∧
    ∀ (c c' : Species → ℝ≥0) (r : Reaction),
      Function.support (src r) ⊆ Function.support c →
      Function.support (src r) ⊆ Function.support c' →
      (K r c < K r c' → ∃ s ∈ Function.support (src r), c s < c' s) ∧
      (K r c' = K r c →
        (∀ s ∈ Function.support (src r), c' s = c s) ∨
        ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
          c s < c' s ∧ c' t < c t)

/-- The species formation rate is the reaction-vector sum weighted by kinetic rates. -/
noncomputable def speciesFormationRate {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) (c : Species → ℝ≥0) : Species → ℝ :=
  coefficientMap src prod (fun r => (K r c : ℝ))

/-- Injectivity on distinct stoichiometrically compatible nonnegative compositions,
at least one of which is strictly positive (Shinar–Feinberg, Definition 4.3). -/
def IsInjective {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  ∀ c c' : Species → ℝ≥0, c' ≠ c →
    (fun s => (c' s : ℝ) - (c s : ℝ)) ∈ stoichiometricSubspace src prod →
    ((∀ s, 0 < c s) ∨ (∀ s, 0 < c' s)) →
    speciesFormationRate src prod K c' ≠ speciesFormationRate src prod K c

/-- A reaction network is concordant if and only if every weakly monotonic kinetics
on it is injective. Equivalently, a discordant network admits a weakly monotonic
kinetics that is not injective. For a concordant network, two stoichiometrically
compatible equilibria with at least one strictly positive must coincide.

Species and reactions are finite, reaction endpoints are distinct, and distinct
reaction indices have distinct ordered endpoints, as in the source's Definition 3.2.
The complex set is the union of the ranges of `src` and `prod`, so it is finite and
each complex participates in a reaction. Coefficients are nonnegative reals; the
kinetics has no continuity or differentiability requirement.

Source: Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks",
Mathematical Biosciences 240 (2012), 92–113,
https://doi.org/10.1016/j.mbs.2012.05.004; numbering in arXiv:1109.2923,
Definitions 3.2, 3.8, 4.1, 4.3, 4.5, Propositions 4.8–4.9 and Theorem 4.11. -/
theorem_wanted isConcordant_iff_forall_isInjective
    (Species Reaction : Type*) [Fintype Species] [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (hDistinct : ∀ r, src r ≠ prod r)
    (hReactions : Function.Injective fun r => (src r, prod r)) :
    (IsConcordant src prod ↔
      ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K → IsInjective src prod K) ∧
    (¬ IsConcordant src prod →
      ∃ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K ∧ ¬ IsInjective src prod K) ∧
    (IsConcordant src prod →
      ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K →
        ∀ c c' : Species → ℝ≥0,
          (fun s => (c' s : ℝ) - (c s : ℝ)) ∈ stoichiometricSubspace src prod →
          ((∀ s, 0 < c s) ∨ (∀ s, 0 < c' s)) →
          speciesFormationRate src prod K c = 0 →
          speciesFormationRate src prod K c' = 0 → c' = c)

end WantedExt.Biology.ConcordanceWanted
