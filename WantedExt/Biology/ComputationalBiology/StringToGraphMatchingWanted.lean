/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
public import Mathlib.Computability.Partrec

/-!
# Complexity of string-to-graph compatibility matching

Complexity statements of Dondi, Mauri and Zoppis for String to Graph Compatibility Matching and
String to Graph Restricted Approximate Matching, with the labeled graphs, compatible paths,
restricted approximate matchings and encoded instances of
`Domains.Biology.ComputationalBiology.StringToGraphMatching`. Encoded instances
`(N, E, ℓ, s)` over an alphabet `β` are read through the repository's canonical bitstring
encoding. `unitCompatibilityDec` accepts the compatible instances over `ℕ` with labels of length
one, and `compatibilityDec Bool` the compatible instances over the binary alphabet `Bool`.

## Statements

* `unitCompatibilityDec_mem_NP`, `polyManyOneRed_satDec_unitCompatibilityDec` (Theorem 1):
  compatibility with labels of length one is in NP, and SAT reduces to it in polynomial time.
* `binaryCompatibilityDec_mem_NP`, `polyManyOneRed_satDec_binaryCompatibilityDec`
  (Theorem 2): the same over a binary alphabet.
* `np_subset_p_of_unitRestrictedMatchingAlgorithm` and
  `np_subset_p_of_binaryRestrictedMatchingAlgorithm` (Theorem 3): a polynomial-time algorithm
  that returns a restricted approximate matching whenever one exists, on the instances with
  labels of length one or on the instances over `Bool`, as every approximation algorithm with
  any factor does, puts NP inside P.
* `unitCompatibility_fpt` (Theorem 6): with labels of length one, compatibility is
  fixed-parameter tractable in the length of the query.

The answer-preserving maps from simple paths behind Theorems 1 and 2 are proved in the model
module (`hasCompatiblePath_iff_exists_nodup_of_length_one`, `hasCompatiblePath_binaryQuery_iff`),
and so is the cost-preserving correspondence with Set Cover behind Theorems 4 and 5
(`exists_isRestrictedApproxMatching_coverGraph_iff`, `exists_isApproxMatching_coverGraph_iff`).
The W[2]-hardness and the logarithmic inapproximability of Theorems 4 and 5 are not stated. The
W-hierarchy of `WantedExt.Complexity.KeyTheorems.ParameterizedWanted` imports the external Cslib
Turing-machine modules, which this build cannot load, and no library states the logarithmic
inapproximability of Set Cover.

## References

* R. Dondi, G. Mauri and I. Zoppis, *Complexity issues of string to graph approximate
  matching*, extended version of a LATA 2020 paper, arXiv:2001.01961 (2020),
  <https://doi.org/10.48550/arXiv.2001.01961>, Sections 3 and 5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **Compatibility with labels of length one is in NP** (Theorem 1, membership). The decision
problem `unitCompatibilityDec`, which accepts the bitstrings that decode to an encoded instance
`(N, E, ℓ, s)` over `ℕ` with labels of length one, well formed and with a path compatible with
`s`, belongs to `Cslib.Complexity.NP`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1, Theorem 1. -/
public theorem_wanted unitCompatibilityDec_mem_NP :
    unitCompatibilityDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to compatibility with labels of length one** (Theorem 1, hardness). There is a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT
(`Cslib.CookLevin.satDec`) to `unitCompatibilityDec`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1, Lemma 1 and
Theorem 1 (by reduction from h-Path). -/
public theorem_wanted polyManyOneRed_satDec_unitCompatibilityDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unitCompatibilityDec

/-- **Binary compatibility is in NP** (Theorem 2, membership). The decision problem
`compatibilityDec Bool`, which accepts the bitstrings that decode to a well-formed encoded
instance over the binary alphabet `Bool` with a path compatible with its query, belongs to
`Cslib.Complexity.NP`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 2. -/
public theorem_wanted binaryCompatibilityDec_mem_NP :
    compatibilityDec Bool ∈ Cslib.Complexity.NP

/-- **SAT reduces to binary compatibility** (Theorem 2, hardness). There is a polynomial-time
many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to
`compatibilityDec Bool`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Lemma 2 and
Theorem 2 (by reduction from h-Path). -/
public theorem_wanted polyManyOneRed_satDec_binaryCompatibilityDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (compatibilityDec Bool)

/-- **Restricted matching is not approximable with labels of length one** (Theorem 3). Let `A`
be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `ℕ` to lists of
numbers such that, on every compatible encoded instance `i` with labels of length one, `A i`
lists the vertices of a restricted approximate matching of the query of `i`, requiring some
number of edit operations. Then `Cslib.Complexity.NP ⊆ Cslib.Complexity.P`. An approximation
algorithm for String to Graph Restricted Approximate Matching with any factor returns such a
matching whenever one exists.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 3. -/
public theorem_wanted np_subset_p_of_unitRestrictedMatchingAlgorithm
    (A : CompatibilityInstance ℕ → List ℕ) (hA : IsPolyTime A)
    (hfeas : ∀ i : CompatibilityInstance ℕ, HasUnitLabels i → IsCompatibleInstance i →
      ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
        ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k) :
    Cslib.Complexity.NP ⊆ Cslib.Complexity.P

/-- **Restricted matching is not approximable over a binary alphabet** (Theorem 3). Let `A` be a
polynomial-time computable map (`IsPolyTime`) from encoded instances over `Bool` to lists of
numbers such that, on every compatible encoded instance `i`, `A i` lists the vertices of a
restricted approximate matching of the query of `i`, requiring some number of edit operations.
Then `Cslib.Complexity.NP ⊆ Cslib.Complexity.P`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 3. -/
public theorem_wanted np_subset_p_of_binaryRestrictedMatchingAlgorithm
    (A : CompatibilityInstance Bool → List ℕ) (hA : IsPolyTime A)
    (hfeas : ∀ i : CompatibilityInstance Bool, IsCompatibleInstance i →
      ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
        ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k) :
    Cslib.Complexity.NP ⊆ Cslib.Complexity.P

open Classical in
/-- **Compatibility with labels of length one is fixed-parameter tractable** (Theorem 6). There
are a computable function `f : ℕ → ℕ` and a polynomial-time computable function `A`
(`IsPolyTime`) from pairs of bitstrings to booleans such that, for every encoded instance `i`
over `ℕ` with labels of length one and query `s`,
`A (bitEncode i, List.replicate (f |s|) true)` decides whether `i` is compatible. This is the
padded form of fixed-parameter time of `FPTTime` with parameter `|s|`; the explicit running time
`2^{O(|s|)} O(|s|^{|s|+1} |V|² log |V|)` of the color-coding algorithm is not recorded.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 5, Theorem 6. -/
public theorem_wanted unitCompatibility_fpt :
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
      ∀ i : CompatibilityInstance ℕ, HasUnitLabels i →
        A (bitEncode i, List.replicate (f i.2.2.2.length) true) = decide (IsCompatibleInstance i)

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
