/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Isotypic components of the regular module and minimal two-sided ideals

* `MathlibExt.RingTheory.isotypicComponents_regular_module`: in the regular left module of a
  finite-dimensional semisimple algebra, the nonzero isotypic components are exactly the minimal
  nonzero two-sided ideals, and every two-sided ideal is the internal direct sum of a set of them.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.RingTheory

universe u v

/-- **Isotypic components and minimal two-sided ideals.** Let $A$ be a finite-dimensional unital
algebra over a field $F$ that is semisimple: every left $A$-module $M$ of finite dimension over
$F$, with an $F$-structure compatible with its $A$-structure, is isomorphic to a direct sum
$\bigoplus_{i \in \iota} S_i$ of simple left $A$-modules $S_i$. In the regular left module
${}_AA$, whose submodules are the left ideals of $A$:

1. a left ideal of $A$ is a nonzero isotypic component exactly when it is a minimal nonzero
   two-sided ideal, that is, a two-sided ideal $I \ne 0$ such that every two-sided ideal
   $J \subseteq I$ is $0$ or $I$;
2. every two-sided ideal $I$ of $A$ is the internal direct sum of a set of such components: the
   components in the set are independent and their sum is $I$.

For a simple left ideal $S$, the isotypic component of type $S$ is the sum of all left ideals
isomorphic to $S$ as left $A$-modules, which are simple; `isotypicComponents A A` is the set of
these components, all of them nonzero.

Source: J. S. Milne, *Group Theory*, version 4.01, Chapter 7, conventions on p. 101 and
Proposition 7.17, p. 108; isotypic components on p. 107. -/
public theorem isotypicComponents_regular_module (F : Type v) {A : Type u} [Field F] [Ring A]
    [Algebra F A] [FiniteDimensional F A]
    (hss : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
      [FiniteDimensional F M], ∃ (ι : Type u) (S : ι → Type u) (_ : ∀ i, AddCommGroup (S i))
        (_ : ∀ i, Module A (S i)), (∀ i, IsSimpleModule A (S i)) ∧
          Nonempty (M ≃ₗ[A] Π₀ i, S i)) :
    (∀ I : Ideal A, I ∈ isotypicComponents A A ↔
      I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ J : Ideal A, J.IsTwoSided → J ≤ I → J = ⊥ ∨ J = I) ∧
    (∀ I : Ideal A, I.IsTwoSided →
      ∃ s ⊆ isotypicComponents A A, sSupIndep s ∧ sSup s = I) := by
  -- The hypothesis, applied to `A` itself, makes the regular module semisimple.
  have : IsSemisimpleRing A := by
    obtain ⟨ι, S, _, _, hS, ⟨e⟩⟩ := hss A
    have : ∀ i, IsSemisimpleModule A (S i) := fun i ↦ by
      have := hS i
      infer_instance
    exact IsSemisimpleModule.congr e
  have hind : sSupIndep (isotypicComponents A A) :=
    sSupIndep_isotypicComponents (R := A) (M := A)
  -- An isotypic component contained in another one is equal to it.
  have key : ∀ {c I : Submodule A A}, c ∈ isotypicComponents A A →
      I ∈ isotypicComponents A A → c ≤ I → c = I := by
    intro c I hc hI hcI
    by_contra hne
    have hle : c ≤ I ⊓ sSup (isotypicComponents A A \ {I}) :=
      le_inf hcI (le_sSup (Set.mem_sdiff_of_mem hc hne))
    rw [(hind hI).eq_bot] at hle
    exact (bot_lt_isotypicComponents hc).ne' (le_bot_iff.mp hle)
  -- A nonzero supremum has a nonzero member.
  have nonzero : ∀ {s : Set (Submodule A A)}, sSup s ≠ ⊥ → ∃ c ∈ s, c ≠ ⊥ := by
    intro s hs
    by_contra hc
    push Not at hc
    exact hs (sSup_eq_bot.mpr hc)
  refine ⟨fun I ↦ ⟨fun hI ↦ ?_, fun ⟨hI2, hne, hmin⟩ ↦ ?_⟩, fun I hI ↦ ?_⟩
  · refine ⟨isFullyInvariant_iff_isTwoSided.mp
      (Submodule.IsFullyInvariant.of_mem_isotypicComponents hI),
      (bot_lt_isotypicComponents hI).ne', fun J hJ hJI ↦ ?_⟩
    rcases eq_or_ne J ⊥ with h | h
    · exact Or.inl h
    obtain ⟨s, hs, hJs⟩ :=
      isFullyInvariant_iff_sSup_isotypicComponents.mp (isFullyInvariant_iff_isTwoSided.mpr hJ)
    obtain ⟨c, hcs, -⟩ := nonzero (s := s) (by rwa [← hJs])
    have hcJ : c ≤ J := by rw [hJs]; exact le_sSup hcs
    have hcI : c = I := key (hs hcs) hI (hcJ.trans hJI)
    refine Or.inr (le_antisymm hJI ?_)
    rw [← hcI]
    exact hcJ
  · obtain ⟨s, hs, hIs⟩ :=
      isFullyInvariant_iff_sSup_isotypicComponents.mp (isFullyInvariant_iff_isTwoSided.mpr hI2)
    obtain ⟨c, hcs, hc0⟩ := nonzero (s := s) (by rwa [← hIs])
    have hcI : c ≤ I := by rw [hIs]; exact le_sSup hcs
    have hc2 : Ideal.IsTwoSided c := isFullyInvariant_iff_isTwoSided.mp
      (Submodule.IsFullyInvariant.of_mem_isotypicComponents (hs hcs))
    obtain h | h := hmin c hc2 hcI
    · exact absurd h hc0
    · rw [← h]
      exact hs hcs
  · obtain ⟨s, hs, hIs⟩ :=
      isFullyInvariant_iff_sSup_isotypicComponents.mp (isFullyInvariant_iff_isTwoSided.mpr hI)
    exact ⟨s, hs, hind.mono hs, hIs.symm⟩

end MathlibExt.RingTheory
