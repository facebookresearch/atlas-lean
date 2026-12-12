/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import MathlibExt.GroupTheory.PermutationStability

/-!
# Sofic groups

Sofic approximations of a group by permutations, and sofic groups.

## References

* V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic 14 (2008),
  no. 4, 449–480.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted

open PermutationStability (normalizedHammingDistance)

/-- `(F, ε)`-sofic approximation of a group by permutations:
the identity is approximately preserved,
multiplication is approximately preserved on the tested finite subset,
and distinct tested elements stay nearly maximally separated.
Distances are the canonical
`PermutationStability.normalizedHammingDistance`. -/
def IsSoficApproximation {G : Type*} [Group G] (F : Finset G) (ε : ℝ)
    (k : ℕ) (φ : G → Equiv.Perm (Fin (k + 1))) : Prop :=
  normalizedHammingDistance (k + 1) (φ 1) 1 < ε ∧
    (∀ g ∈ F, ∀ h ∈ F,
      normalizedHammingDistance (k + 1) (φ (g * h)) ((φ g) * (φ h)) < ε) ∧
    ∀ g ∈ F, ∀ h ∈ F, g ≠ h →
      1 - ε < normalizedHammingDistance (k + 1) (φ g) (φ h)

/-- Soficity predicate for groups: every finite
subset and every positive real tolerance admits a finite permutation
model with an approximately multiplicative and approximately
injective map. -/
def IsSofic (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (φ : G → Equiv.Perm (Fin (k + 1))), IsSoficApproximation F ε k φ

end MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted
