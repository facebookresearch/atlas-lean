/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHELLABILITY is NP-complete

Source:
X. Goaoc, P. Paták, Z. Patáková, M. Tancer and U. Wagner, "Shellability is NP-complete",
Journal of the ACM 66 (2019), Article 21, doi:10.1145/3314024 (conference version: SoCG 2018;
preprint arXiv:1711.08436).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShellabilityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-!
# SHELLABILITY is NP-complete

Fix `d ≥ 2`. INSTANCE: a pure `d`-dimensional finite abstract simplicial complex `K`, given by
its facets. QUESTION: is `K` shellable, that is, is there a linear ordering `σ₁, σ₂, …, σₙ` of
the facets of `K` such that, for every `i ≥ 2`, `σᵢ ∩ (⋃_{j < i} σⱼ)` is a pure
`(d - 1)`-dimensional simplicial complex? (Goaoc et al., Section 1; there a simplex `σ` also
stands for the complex of all its faces.)

Complexes are the repository's finite abstract simplicial complexes on the vertex set `ℕ`
(`MathlibExt.Combinatorics.RationalSimplicialHomologyShared`): finite families of finite sets
closed under taking subsets, with the empty face, as in Goaoc et al., Section 2. A face with
`k + 1` vertices has dimension `k`. The instance lists the facets, each a list of `d + 1`
distinct vertices; `K` is the family of all subsets of the listed facets (`complex`). Since
the listed sets all have `d + 1` elements, none contains another, so they are exactly the facets
of `K` (`IsFacet`), and `K` is pure of dimension `d`.

A face of `σᵢ ∩ (⋃_{j < i} σⱼ)` is a subset of `σᵢ` that lies in some `σⱼ` with `j < i`
(`intersectionComplex`). Being pure `(d - 1)`-dimensional means having dimension `d - 1` (its
largest face has `d` vertices, `topCard`) with every facet of dimension `d - 1` (every facet has
`d` vertices).

For each fixed `d ≥ 2` the problem is NP-complete (Goaoc et al., abstract and Theorem 1 with
Corollary 3); membership in NP is their Remark 2 (a shelling order is checkable in polynomial
time). The family is stated as one theorem with `d` and `2 ≤ d` as parameters.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SHELLABILITY belongs to NP for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted shellability_mem_NP (d : ℕ) (hd : 2 ≤ d) :
    shellabilityDec d ∈ Cslib.Complexity.NP

/-- **SAT reduces to SHELLABILITY for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Goaoc, Paták, Patáková, Tancer and Wagner (2019). -/
public theorem_wanted satDec_polyManyOneRed_shellability (d : ℕ) (hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (shellabilityDec d)

end MetaMathlibExt.Complexity.NPComplete.Shellability
