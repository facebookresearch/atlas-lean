/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Existence of nonsofic groups
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import MathlibExt.GroupTheory.PermutationStability
public import Batteries.Util.ProofWanted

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

/-- Existence question for nonsofic groups:
does there exist a group `G` with `¬ IsSofic G`? Stated as a proposition
only. -/
def NonsoficGroupExistence.{u} : Prop :=
  ∃ (G : Type u) (_ : Group G), ¬ IsSofic G
/--
`NonsoficGroupExistence` in full, as a statement: there is a group `G`, in the universe of the
statement, that is not sofic in the sense of `IsSofic`.

Pestov (2008) states that "it is still unknown if every group is hyperlinear and/or sofic": V. G.
Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic 14 (2008), no. 4,
449–480, abstract.

OpenAI's preprint *Ten Advances in Mathematics and Theoretical Computer Science* (August 2026), an
unrefereed manuscript, claims in its part "Nonsofic groups exist", Theorem 1.1, that the unit group
of the binary Leavitt algebra `L_{F₂}(1, 2)` is not sofic. F. Fournier-Facio (arXiv:2608.02025), G.
Kun and A. Thom (arXiv:2608.06222), and H. Sandhu and A. Thom (arXiv:2610.24836), in unrefereed
preprints, claim further nonsofic groups.
-/
public theorem_wanted NonsoficGroupExistence_holds : NonsoficGroupExistence

end MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted
