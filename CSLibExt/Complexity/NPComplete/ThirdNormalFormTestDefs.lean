/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Databases.NormalForms
public import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs

/-!
# THIRD NORMAL FORM TEST: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.ThirdNormalFormTestWanted`
use, moved here so that their proofs can import them. `IsThirdNormalForm` is stated as CSLibExt's
`Cslib.Databases.Is3NF` on the full scheme.

INSTANCE: a relation scheme: a set `U` of attribute names and a collection `F` of functional
dependencies on `U`.
QUESTION: is `⟨U, F⟩` in third normal form, i.e., for every nontrivial dependency `X → A` in
the closure `F⁺` of `F` (`X ⊆ U`, `A ∈ U - X`), is `X` a superkey or `A` a prime attribute (an
attribute belonging to some key)?

Jou and Fischer prove that recognizing third normal form relation schemes is NP-complete (the
problem of their title; Demetrovics, Hencsey, Libkin and Muchnik record it as "recognizing 3NF
is NP-complete in the case of relation schemes").

The attribute names are `0, …, n - 1`, the elements of `Fin n`; a dependency is a pair of lists
of names, read as the pair of their sets, by `PrimeAttributeName.deps`, whose docstring explains
why CSLibExt's `Cslib.Databases.Derives` (Armstrong's axioms) generates the closure `F⁺`. A
superkey is `Cslib.Databases.IsSuperkey` (`X → U` is derivable) and a key is
`Cslib.Databases.IsCandidateKey` (a superkey no proper subset of which is a superkey), as in
`PrimeAttributeNameDefs`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
J. H. Jou and P. C. Fischer, "The complexity of recognizing 3NF relation schemes", Information
Processing Letters 14 (1982), 187-190, doi:10.1016/0020-0190(82)90034-5;
J. Demetrovics, G. Hencsey, L. Libkin and I. Muchnik, "Normal form relation schemes: a new
characterization", Acta Cybernetica 10 (1992), 141-153 ("recognizing 3NF is NP-complete in the
case of relation schemes", citing Jou and Fischer).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName (deps)

/-- An instance: the number `n` of attribute names (`U = Fin n`) and the functional
dependencies `F` as pairs of lists of names. -/
abbrev ThirdNormalFormTestInstance := ℕ × List (List ℕ × List ℕ)

/-- Third normal form of the scheme `⟨Fin n, F⟩`: every nontrivial derivable dependency
`X → {a}` (`a ∉ X`) has `X` a superkey or `a` in some key (`Cslib.Databases.Is3NF` on the full
scheme). -/
def IsThirdNormalForm (n : ℕ) (F : Finset (Cslib.Databases.FD (Fin n))) : Prop :=
  Cslib.Databases.Is3NF F (Finset.univ : Finset (Fin n))

/-- Well-formedness of an instance: every dependency is a pair of subsets of `U`. -/
def WellFormed (i : ThirdNormalFormTestInstance) : Prop :=
  ∀ p ∈ i.2, (∀ a ∈ p.1, a < i.1) ∧ ∀ a ∈ p.2, a < i.1

/-- The scheme `⟨U, F⟩` is in third normal form. -/
def ThirdNormalFormTestFeasible (i : ThirdNormalFormTestInstance) : Prop :=
  IsThirdNormalForm i.1 (deps i.1 i.2)

open Classical in
/-- THIRD NORMAL FORM TEST as a decision problem over bitstrings. -/
noncomputable def thirdNormalFormTestDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ThirdNormalFormTestInstance) x with
  | some i => decide (WellFormed i ∧ ThirdNormalFormTestFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
