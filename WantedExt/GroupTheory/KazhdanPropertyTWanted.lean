/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

set_option autoImplicit false

universe u

def IsQEInvariantVector {G E : Type u} [Group G] [NormedAddCommGroup E] [Module ℂ E]
    (π : Representation ℂ G E) (Q : Set G) (ε : ℝ) (ξ : E) : Prop :=
  ξ ≠ 0 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε * ‖ξ‖

def AlmostHasInvariantVectors {G E : Type u} [TopologicalSpace G] [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∀ (Q : Set G) (ε : ℝ), IsCompact Q → 0 < ε → ∃ ξ : E, IsQEInvariantVector π Q ε ξ

def HasNonzeroInvariantVector {G E : Type u} [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ ∀ g : G, π g ξ₀ = ξ₀

def IsKazhdanPair {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (Q : Set G) (ε : ℝ) : Prop :=
  IsCompact Q ∧ 0 < ε ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Representation ℂ G E),
      (∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖) →
      (∀ ξ : E, Continuous fun g => π g ξ) →
      (∃ ξ : E, IsQEInvariantVector π Q ε ξ) →
      HasNonzeroInvariantVector π

/-- **Kazhdan's property (T) for locally compact groups.** Let `G` be a locally compact
Hausdorff topological group. Then `G` has Kazhdan's property (T) when `G` admits a Kazhdan
pair, that is, `HasPropertyT G ↔ ∃ Q ε, IsKazhdanPair Q ε`, where a pair `(Q, ε)` with
`Q ⊆ G` compact and `ε > 0` is a Kazhdan pair when every strongly continuous unitary
representation `(π, H)` of `G` on a complex Hilbert space `H : Type u` in the same universe
as `G` that admits a `(Q, ε)`-invariant vector admits a nonzero invariant vector
(`IsKazhdanPair Q ε ↔ IsCompact Q ∧ 0 < ε ∧` for every complex Hilbert space `E : Type u`
and every strongly continuous unitary `π : Representation ℂ G E`,
`(∃ ξ, IsQEInvariantVector π Q ε ξ) → HasNonzeroInvariantVector π`; the `(Q, ε)`-invariance
condition `ξ ≠ 0 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε * ‖ξ‖` is equivalently
`sup_{g ∈ Q} ‖π(g)ξ - ξ‖ < ε * ‖ξ‖`). Hilbert spaces range over `Type u`, the universe of
`G`. This existential Kazhdan-pair condition is equivalent to the universal
almost-invariant-vector characterization (`HasPropertyT G ↔` for every complex Hilbert
space `E : Type u` and every strongly continuous unitary `π : Representation ℂ G E`,
`AlmostHasInvariantVectors π → HasNonzeroInvariantVector π`), where `π` almost has
invariant vectors when it admits a `(Q, ε)`-invariant vector for every compact `Q ⊆ G` and
every `ε > 0`.

Sources: Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*,
New Mathematical Monographs 11, Cambridge University Press, 2008,
[DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1,
Section 1.1 (Definitions 1.1.1 and 1.1.3); D. A. Kazhdan, *Connection of the dual space of
a group with the structure of its closed subgroups*, Functional Analysis and Its
Applications 1 (1967), 63–65, [DOI 10.1007/BF01075866](https://doi.org/10.1007/BF01075866).
-/
public def_wanted HasPropertyT (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] : Prop

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
