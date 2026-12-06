/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import WantedExt.GroupTheory.HyperbolicEquationallyNoetherianKourovka14Problem19Wanted

@[expose] public section

namespace MathlibExt.GroupTheory.DiophantineProblemWithAbelianPredicatesWanted

open MathlibExt.GroupTheory.HyperbolicEquationallyNoetherianKourovka14Problem19Wanted
  (solutions)

/-- A signed word in `n` fixed generators and variables indexed by natural numbers. -/
abbrev EquationWord (n : ℕ) := List ((Fin n ⊕ ℕ) × Bool)

/-- The variable count and two finite lists of equation words. Constants in the second list
are words in the images of the fixed generators in the abelianization. -/
abbrev ProblemInput (n : ℕ) :=
  ℕ × List (EquationWord n) × List (EquationWord n)

/-- Interpret a finite list of words as a finite system over `G`. Out-of-range variable
indices are sent to `1`; `hasSolution` excludes inputs containing them. -/
def systemOfWords {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) (m : ℕ) (words : List (EquationWord n)) :
    Set (Monoid.Coprod G (FreeGroup (Fin m))) :=
  let interpret : FreeGroup (Fin n ⊕ ℕ) →* Monoid.Coprod G (FreeGroup (Fin m)) :=
    FreeGroup.lift (Sum.elim
      (fun i => Monoid.Coprod.inl (φ (FreeGroup.of i)))
      (fun j => if h : j < m then Monoid.Coprod.inr (FreeGroup.of ⟨j, h⟩) else 1))
  (fun w => interpret (FreeGroup.mk w)) '' {w | w ∈ words}

/-- A well-formed input has a solution if one assignment satisfies its first system in `G`
and its pointwise abelianization satisfies its second system in `Group.Abelianization G`. -/
def hasSolution {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) (input : ProblemInput n) : Prop :=
  (∀ w ∈ input.2.1 ++ input.2.2, ∀ (j : ℕ) (sign : Bool),
    (Sum.inr j, sign) ∈ w → j < input.1) ∧
  ∃ x : Fin input.1 → G,
    x ∈ solutions (systemOfWords φ input.1 input.2.1) ∧
    (fun i => Group.Abelianization.of (x i)) ∈
      solutions (systemOfWords (Group.Abelianization.of.comp φ) input.1 input.2.2)

/-- **The Diophantine problem with abelian predicates.** For a group `G` with fixed finite
generating family represented by the surjection `φ`, define solvability of `DP(G, ab)`
to mean computability of `hasSolution φ` on finite word inputs.

An input specifies finitely many unknowns, a finite system over `G`, and a finite system
with the same unknowns over `G / [G, G]`. Constants are represented by words in the fixed
generators, or their abelianization images. A positive answer requires a single assignment
solving the first system whose abelianization solves the second. Malformed variable indices
are rejected. Surjectivity of abelianization ensures that all abelianization constants have
such word representatives. An equality `ab(g) = ab(h)` is the equation
`ab(g) * ab(h)⁻¹ = 1`, giving the abelian predicate in the existential positive formulation.

The subtype specifies the definition of algorithmic solvability; it does not assert that
this proposition holds for every finitely generated group.

Source: L. Ciobanu and A. Garreta, *Group equations with abelian predicates*, International
Mathematics Research Notices 2024, no. 5, 4119–4159, DOI: 10.1093/imrn/rnad179;
arXiv:2204.13946v1, Sections 2.1–2.2. -/
public def_wanted diophantineProblemWithAbelianPredicates
    (G : Type*) [Group G] (n : ℕ) (φ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) :
    {solvable : Prop // solvable ↔ ComputablePred (hasSolution φ)}

end MathlibExt.GroupTheory.DiophantineProblemWithAbelianPredicatesWanted
