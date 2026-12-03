/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Batteries.Util.ProofWanted

noncomputable section

open scoped ComplexConjugate

namespace MathlibExt.Analysis.NaimarkProblemForNonseparableCAlgebrasWanted

universe u

/-- A bundled complex Hilbert space in universe `u`: a carrier type with a normed additive group
structure, a complex inner product space structure, and completeness. -/
structure ComplexHilbertSpace where
  /-- The underlying type of the Hilbert space. -/
  Carrier : Type u
  normedAddCommGroup : NormedAddCommGroup Carrier
  innerProductSpace : InnerProductSpace ℂ Carrier
  completeSpace : CompleteSpace Carrier

attribute [instance] ComplexHilbertSpace.normedAddCommGroup
  ComplexHilbertSpace.innerProductSpace ComplexHilbertSpace.completeSpace

/-- A representation of `A` on `H`: a non-unital star algebra homomorphism over `ℂ` from `A` to the
bounded operators on `H`. Nondegeneracy is not required. -/
abbrev Representation (A : Type u) [NonUnitalCStarAlgebra A]
    (H : ComplexHilbertSpace.{u}) :=
  A →⋆ₙₐ[ℂ] (H.Carrier →L[ℂ] H.Carrier)

/-- The submodule `M` is invariant under every operator `π a`; `M` need not be closed. -/
def IsInvariant {A : Type u} [NonUnitalCStarAlgebra A]
    {H : ComplexHilbertSpace.{u}} (π : Representation A H)
    (M : Submodule ℂ H.Carrier) : Prop :=
  ∀ (a : A) (x : H.Carrier), x ∈ M → π a x ∈ M

/-- `π` is irreducible: it is not the zero representation, and every closed invariant submodule is
`⊥` or `⊤`. -/
def IsIrreducible {A : Type u} [NonUnitalCStarAlgebra A]
    {H : ComplexHilbertSpace.{u}} (π : Representation A H) : Prop :=
  (∃ (a : A) (x : H.Carrier), π a x ≠ 0) ∧
    ∀ M : Submodule ℂ H.Carrier,
      IsClosed (M : Set H.Carrier) → IsInvariant π M → M = ⊥ ∨ M = ⊤

/-- `π` and `ρ` are unitarily equivalent: some surjective linear isometry `U` from `H` to `K`
satisfies `U (π a x) = ρ a (U x)` for all `a` and `x`. -/
def UnitarilyEquivalent {A : Type u} [NonUnitalCStarAlgebra A]
    {H K : ComplexHilbertSpace.{u}} (π : Representation A H) (ρ : Representation A K) : Prop :=
  ∃ U : H.Carrier ≃ₗᵢ[ℂ] K.Carrier,
    ∀ (a : A) (x : H.Carrier), U (π a x) = ρ a (U x)

/-- Any two irreducible representations of `A` on Hilbert spaces in universe `u` are unitarily
equivalent; this holds vacuously when there are none. -/
def AllIrreducibleRepresentationsEquivalent (A : Type u)
    [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H K : ComplexHilbertSpace.{u}) (π : Representation A H) (ρ : Representation A K),
    IsIrreducible π → IsIrreducible ρ → UnitarilyEquivalent π ρ

/-- The compact bounded operators on `H`, as a subtype of `H.Carrier →L[ℂ] H.Carrier`. -/
abbrev CompactOperators (H : ComplexHilbertSpace.{u}) :=
  {T : H.Carrier →L[ℂ] H.Carrier // IsCompactOperator T}

/-- A hand-encoded `*`-isomorphism from `A` onto the compact operators on `H`: a bijection that
preserves zero, addition, multiplication (as composition), complex scalar multiplication, and
`star` (as the adjoint), each stated on the underlying operators. -/
structure CompactOperatorAlgebraEquiv (A : Type u)
    [NonUnitalCStarAlgebra A] (H : ComplexHilbertSpace.{u}) where
  /-- The underlying bijection from `A` to the compact operators on `H`. -/
  toEquiv : A ≃ CompactOperators H
  map_zero : ((toEquiv 0 : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) = 0
  map_add : ∀ a b : A,
    ((toEquiv (a + b) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      (toEquiv a : H.Carrier →L[ℂ] H.Carrier) +
        (toEquiv b : H.Carrier →L[ℂ] H.Carrier)
  map_mul : ∀ a b : A,
    ((toEquiv (a * b) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      (toEquiv a : H.Carrier →L[ℂ] H.Carrier) ∘L
        (toEquiv b : H.Carrier →L[ℂ] H.Carrier)
  map_smul : ∀ (c : ℂ) (a : A),
    ((toEquiv (c • a) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      c • (toEquiv a : H.Carrier →L[ℂ] H.Carrier)
  map_star : ∀ a : A,
    ((toEquiv (star a) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      ContinuousLinearMap.adjoint (toEquiv a : H.Carrier →L[ℂ] H.Carrier)

/-- `A` is isomorphic, in the sense of `CompactOperatorAlgebraEquiv`, to the compact operators on
some Hilbert space in universe `u`. -/
def IsAlgebraOfCompactOperators (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ H : ComplexHilbertSpace.{u}, Nonempty (CompactOperatorAlgebraEquiv A H)

/-- Naimark's problem for nonseparable algebras as encoded: every possibly non-unital C*-algebra `A`
in universe `u` that is not separable, and whose irreducible representations on Hilbert spaces
in universe `u` are all unitarily equivalent, satisfies `IsAlgebraOfCompactOperators`. -/
def statement : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (_hA : ¬ TopologicalSpace.SeparableSpace A)
    (_hπ : AllIrreducibleRepresentationsEquivalent A),
    IsAlgebraOfCompactOperators A

/--
Claimed not to hold (unrefereed): Target: every nonseparable (nonunital allowed) C*-algebra in universe u whose
irreducible representations on Hilbert spaces of universe u are all equivalent is isomorphic to
compact operators. Lean main gives, at any universes u,v,w, a unital simple infinite-dimensional
C*-algebra with a faithful tracial state, unique irreducible representation up to unitary
equivalence, and not *-isomorphic onto the compacts of any H; specializing u=v=w refutes the
target once nonseparability is supplied, which follows from Rosenberg's classical theorem
(separable algebras with this property are elementary) or directly from Tanaka's
density-continuum example. Adequacy closes as source_faithful. An independent two-kernel replay
receipt exists. Specializing universes u=v=w, the Lean theorem refutes the existing target: the
algebra is unital and infinite-dimensional, so it is not K(H), and it is nonseparable by
Rosenberg's theorem or by Tanaka's density 2^aleph0. Tanaka's independent ZFC construction
corroborates. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: OpenAI, 'A counterexample to Naimark's problem
in ZFC' (Sept 24, 2026), family 297,
https://raw.githubusercontent.com/openai/math/main/preprints/A-counterexample-to-Naimarks-problem-in-ZFC-September-24-2026/naimark-counterexample-zfc.pdf;
cert-machine (Carlos Toledo), independent Comparator and two-kernel replay of Naimark, GitHub
Actions run 38015544207,
https://github.com/carlostoledo1891/cert-machine/blob/a8f92f8e74893ff9afd167fd55310ad5afbc4958/corpus/openai-math/kernel-runs/38015544207/Naimark.json;
cert-machine (Carlos Toledo), independent Comparator and two-kernel replay of Naimark, GitHub
Actions run 38050007619,
https://github.com/carlostoledo1891/cert-machine/blob/910dddee72220b30c85da00fc414b6c987f8c954/corpus/openai-math/kernel-runs/38050007619/Naimark.json;
R. Tanaka, A separably representable counterexample to Naimark's problem in ZFC,
arXiv:2609.26930, https://arxiv.org/abs/2609.26930; OpenAI Aftermath wiki (relays T. Chow: N.
Weaver thinks the written proof is okay),
https://openai-aftermath.mathnt.net/index.php?title=Naimark%27s_problem. Moved from
`OpenConjectures/Analysis/NaimarkProblemForNonseparableCAlgebras`.
-/
theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.NaimarkProblemForNonseparableCAlgebrasWanted
