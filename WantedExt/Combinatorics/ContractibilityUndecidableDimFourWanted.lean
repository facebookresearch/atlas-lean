/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Computability.Primrec.List
public import Mathlib.Basic.Real.Basic

/-!
# Contractibility is undecidable in dimension four

No algorithm takes a finite simplicial complex of dimension four, given by its list of faces,
and decides whether its geometric realization is contractible; allowing dimension at most four
does not give a decidable problem either.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Combinatorics.ContractibilityUndecidableDimFourWanted

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Cslib.Decidability
open scoped BigOperators

abbrev ContractibilityInput := List (List ℕ)

def faces (i : ContractibilityInput) : Finset (Finset ℕ) :=
  (i.map List.toFinset).toFinset

def geometricRealizationSet (K : Finset (Finset ℕ)) : Set (ℕ → ℝ) :=
  { f | (∀ v, 0 ≤ f v) ∧ ∃ S ∈ K, (∀ v ∉ S, f v = 0) ∧ ∑ v ∈ S, f v = 1 }

def IsContractibleFourComplex (i : ContractibilityInput) : Prop :=
  IsSimplicialComplex (faces i) ∧ topCard (faces i) = 5 ∧
    ContractibleSpace (geometricRealizationSet (faces i))

def IsContractibleAtMostFourComplex (i : ContractibilityInput) : Prop :=
  IsSimplicialComplex (faces i) ∧ topCard (faces i) ≤ 5 ∧
    ContractibleSpace (geometricRealizationSet (faces i))

/-- **Contractibility is undecidable in dimension four.** There is no algorithm that takes a
finite simplicial complex `Δ` of dimension four, given by its list of faces, and always decides
whether its geometric realization `|Δ|` is contractible; allowing all inputs of dimension at most
four does not give a decidable problem either.

The input is a list of faces (`ContractibilityInput = List (List ℕ)`), read as the finite set
`faces i`; validity is downward-closure (`IsSimplicialComplex`), dimension four is largest face
size five (`topCard = 5`, i.e. `dim + 1`), and at most four is `topCard ≤ 5`. The geometric
realization is the set of nonnegative functions `ℕ → ℝ` supported on some face and summing to
one, with the subspace topology; contractibility is `ContractibleSpace` of that type.
Decidability is by multi-stack machines (`TM2Decidable`).

Sources: A. Chen, F. Frick and A. Shiu, *Neural codes, decidability, and a new local obstruction
to convexity*, SIAM J. Appl. Algebra Geom. 3 (2019), 44–66, https://doi.org/10.1137/18M1186563
(arXiv:1803.11516v2), Lemma 4.2 (dimension four) and Lemma 5.5 (elementary collapses preserve
homotopy type); M. Tancer, *Recognition of collapsible complexes is NP-complete*, Discrete Comput.
Geom. 55 (2016), 21–38, https://doi.org/10.1007/s00454-015-9747-1 (arXiv:1211.6254v2, Appendix A,
Theorem 11 for dimension bound `d ≥ 5`, with the paragraph after its proof sketch lowering the
bound to four via successive collapses of 5-simplices across free 4-faces). -/
public theorem_wanted not_tm2Decidable_contractibleDimFour :
    ¬ TM2Decidable IsContractibleFourComplex ∧
      ¬ TM2Decidable IsContractibleAtMostFourComplex

end MathlibExt.Combinatorics.ContractibilityUndecidableDimFourWanted
