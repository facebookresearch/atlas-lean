/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# k-ANONYMITY (entry suppression) is NP-complete

Source:
A. Meyerson and R. Williams, "On the complexity of optimal k-anonymity", Proceedings of the
23rd ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2004),
223-228, doi:10.1145/1055558.1055591, Definition 2.1 and Theorem 3.1 (NP-hard for every
`k ≥ 3` when the alphabet is not bounded).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KAnonymityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KAnonymity

/-!
# k-ANONYMITY (entry suppression) is NP-complete

INSTANCE: a set `V = {v₁, …, vₙ} ⊆ Σᵐ` of vectors (the rows of a table with `m` attributes over
an alphabet `Σ`), and natural numbers `k` and `l`. QUESTION: is there a suppressor `t` on `V`,
that is, a map `t : V → (Σ ∪ {*})ᵐ` with `t(v)[a] ∈ {v[a], *}` for every `v ∈ V` and every
coordinate `a`, such that `t(V)` is `k`-anonymous (for every `v ∈ V` there are `k - 1` other
vectors `w ∈ V` with `t(w) = t(v)`) and the total number of coordinates suppressed by `t` is at
most `l`?

The alphabet is `ℕ`; the rows are a duplicate-free list of length-`m` lists, matching
Meyerson and Williams's set `V`. A suppressor is given by the positions it suppresses,
`sup : row → coordinate → Bool`; the suppressed row `t(v)` has `none` (the symbol `*`) at the
suppressed coordinates and `some (v[a])` elsewhere. "There are `k - 1` other vectors with the
same image" is stated as "at least `k` rows, the row itself included, have the same image".

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **k-ANONYMITY with entry suppression belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted kAnonymity_mem_NP :
    kAnonymityDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to k-ANONYMITY with entry suppression.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Meyerson and Williams (2004), Theorem 3.1. -/
public theorem_wanted satDec_polyManyOneRed_kAnonymity :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kAnonymityDec

end MetaMathlibExt.Complexity.NPComplete.KAnonymity
