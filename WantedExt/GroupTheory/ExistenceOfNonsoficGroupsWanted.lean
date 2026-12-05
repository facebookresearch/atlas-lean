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

/-! Source record `OWR-14299906-006`. -/

open PermutationStability (normalizedHammingDistance)

/-- `(F, ε)`-sofic approximation of a group by permutations, from
[OWR-14299906-006]: the identity is approximately preserved,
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

/-- Soficity predicate for groups from [OWR-14299906-006]: every finite
subset and every positive real tolerance admits a finite permutation
model with an approximately multiplicative and approximately
injective map. -/
def IsSofic (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (φ : G → Equiv.Perm (Fin (k + 1))), IsSoficApproximation F ε k φ

/-- Existence question for nonsofic groups from [OWR-14299906-006]:
does there exist a group `G` with `¬ IsSofic G`? Stated as a proposition
only; the source leaves the question open. -/
def NonsoficGroupExistence.{u} : Prop :=
  ∃ (G : Type u) (_ : Group G), ¬ IsSofic G
/--
Claimed to hold (unrefereed): Fournier-Facio, Kun-Thom, and Sandhu-Thom establish nonsofic groups independently
of the original proof claim; Sandhu-Thom give a finitely generated hyperbolic example. This
proves the registered existential in every universe by lifting the countable example. The finite
permutation approximation and normalized Hamming distance definitions are retained unchanged.
This records only the registered targets as reported, unrefereed. Retained companion definitions
are not promoted to proved or wanted assertions; no external proof was replayed or imported by
this migration. Source: Francesco Fournier-Facio, A torsion-free non-sofic group (2026),
https://arxiv.org/abs/2608.02025; Gabor Kun and Andreas Thom, Nonsofic wreath products of
residually finite groups (2026), https://arxiv.org/abs/2608.06222; Harjas Sandhu and Andreas
Thom, An example of a non-sofic hyperbolic group (2026), https://arxiv.org/abs/2610.24836; The
Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/ExistenceOfNonsoficGroups`.
-/
public theorem_wanted NonsoficGroupExistence_holds : NonsoficGroupExistence

end MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted
