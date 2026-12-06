/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OPTIMUM INDEX SELECTION is NP-complete

Source:
D. Comer, "The difficulty of optimum index selection", ACM Transactions on Database Systems 3
(1978), 440-445, doi:10.1145/320289.320296 (read in the report version, Purdue University
Computer Sciences Department, CSD-TR 248, September 1977), Section 2 (the Optimum Index
Selection Problem, OISP) and Theorem 1 (OISP is NP-complete, by a reduction from 3-SAT that
builds a file with attribute values `0` and `1`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimumIndexSelectionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

/-!
# OPTIMUM INDEX SELECTION is NP-complete

INSTANCE: a file `F` with `n` records and `k` attributes, and an integer `p`. QUESTION: does
there exist an indexing set for `F` with size no more than `p`?

Comer (Section 2) defines a file as a set of `n` records `r = (v₁, …, v_k)`, `vᵢ` a value of
the `i`-th attribute (a single relation in the relational model). Attribute `i` distinguishes
two records iff they differ in the `i`-th component, and `I ⊆ {1, …, k}` is an indexing set iff
any pair of records in `F` is distinguished by some attribute in `I`; its size is `|I|`. Here
records are lists of `k` natural numbers (attribute values from finite sets, numbered), the file
is a duplicate-free list of records (a set, as a relation is), the attributes are `Fin k`, and
an indexing set is a `Finset (Fin k)`.

Comer proves OISP NP-complete (Theorem 1) by a reduction from 3-SAT whose files take only the
values `0` and `1` ("the result is strong in that it applies even if the attribute values are
restricted to the binary range"); the files here are unrestricted. For binary files the problem
is MINIMUM TEST SET (`MinimumTestSetWanted`) with the records as the elements and the attributes
as the tests; with more than two values an attribute is one test that separates every pair of
records with different values. Membership in NP: the indexing set is the certificate.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

/-- **OPTIMUM INDEX SELECTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted optimumIndexSelection_mem_NP :
    optimumIndexSelectionDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to OPTIMUM INDEX SELECTION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Comer (1978), Section 2 and Theorem 1. -/
public theorem_wanted sat3Dec_polyManyOneRed_optimumIndexSelection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec optimumIndexSelectionDec

end MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection
