/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import CSLibExt.Databases.NormalForms
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs

/-!
# OPTIMAL COVER OF FUNCTIONAL DEPENDENCIES: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.OptimalFunctionalDependencyCoverWanted` use, moved here unchanged
so that their proofs can import them.

INSTANCE: a set `U` of attributes, a set `F` of functional dependencies over `U`, and an integer
`K`.
QUESTION: is there a set `G` of functional dependencies over `U` equivalent to `F` (`F⁺ = G⁺`)
whose size, the number of attribute symbols `∑_{X → Y ∈ G} (|X| + |Y|)`, is at most `K`?

Maier (1980) calls a set of dependencies *optimal* when no equivalent set has fewer attribute
symbols, and proves that finding an optimal cover is NP-complete; his book (1983, Section 5.7)
measures `{AB → C, CD → E, AC → IJ}` as size `10`.

The attributes are `U = {0, ..., a - 1}`, as `Fin a`. Each functional dependency of `F` is a pair
of attribute lists, read as the dependency `Cslib.Databases.FD` between the two attribute sets;
`MinimumCardinalityKey.deps` turns the list into the set `F`. Two sets of dependencies are
equivalent (`Cslib.Databases.Equivalent`) when each derives every dependency of the other with
Armstrong's axioms (`Cslib.Databases.Derives`); this is `F⁺ = G⁺` (Maier's Definition 5.1), and by
Armstrong's theorem (`Cslib.Databases.derives_iff_entails`) it is the same as semantic
implication.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
D. Maier, "Minimum covers in the relational database model", Journal of the ACM 27 (1980),
664-674, doi:10.1145/322217.322223;
D. Maier, *The Theory of Relational Databases*, Computer Science Press (1983), Chapter 5,
Definition 5.1 and Section 5.7 (optimal covers; finding one is NP-complete).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimalFunctionalDependencyCover

/-- An instance: the number of attributes `a` (attributes `0, ..., a - 1`), the functional
dependencies (pairs of attribute lists `(X, Y)` for `X → Y`), and the bound `K`. -/
abbrev OptimalFunctionalDependencyCoverInstance := ℕ × List (List ℕ × List ℕ) × ℕ

/-- Well-formedness of an instance: every dependency mentions only attributes of `U`. -/
def WellFormed (i : OptimalFunctionalDependencyCoverInstance) : Prop :=
  ∀ f ∈ i.2.1, (∀ x ∈ f.1, x < i.1) ∧ ∀ x ∈ f.2, x < i.1

/-- The size of a set of functional dependencies: its number of attribute symbols. -/
def size {A : Type*} (G : Finset (Cslib.Databases.FD A)) : ℕ :=
  ∑ g ∈ G, (g.lhs.card + g.rhs.card)

/-- Some set `G` of functional dependencies over `U`, equivalent to `F` and of size at most
`K`. -/
def OptimalFunctionalDependencyCoverFeasible
    (i : OptimalFunctionalDependencyCoverInstance) : Prop :=
  ∃ G : Finset (Cslib.Databases.FD (Fin i.1)),
    Cslib.Databases.Equivalent (MinimumCardinalityKey.deps i) G ∧ size G ≤ i.2.2

open Classical in
/-- OPTIMAL COVER OF FUNCTIONAL DEPENDENCIES as a decision problem over bitstrings. -/
noncomputable def optimalFunctionalDependencyCoverDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OptimalFunctionalDependencyCoverInstance) x with
  | some i => decide (WellFormed i ∧ OptimalFunctionalDependencyCoverFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.OptimalFunctionalDependencyCover
