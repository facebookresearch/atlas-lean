/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# THIRD NORMAL FORM TEST is NP-complete

Source:
J. H. Jou and P. C. Fischer, "The complexity of recognizing 3NF relation schemes", Information
Processing Letters 14 (1982), 187-190, doi:10.1016/0020-0190(82)90034-5;
J. Demetrovics, G. Hencsey, L. Libkin and I. Muchnik, "Normal form relation schemes: a new
characterization", Acta Cybernetica 10 (1992), 141-153 ("recognizing 3NF is NP-complete in the
case of relation schemes", citing Jou and Fischer).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThirdNormalFormTestDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName (deps)

/-!
# THIRD NORMAL FORM TEST is NP-complete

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
`PrimeAttributeNameWanted`.

Membership in NP, with the number `n` of attributes in binary: if `X → A` is a nontrivial
dependency of `F⁺` with `X` not a superkey and `A` not prime, then computing the closure of `X`
from `F` adds `A` through some `W → Z` in `F` with `W` inside the closure of `X` (so `W` is not a
superkey) and `A ∈ Z - W`. So `⟨U, F⟩` is in third normal form if and only if, for every
`W → Z` in `F` and every `A ∈ Z - W`, `W` is a superkey or `A` lies in some key. An attribute that
occurs on no right-hand side of `F` is derivable only from sets containing it, so it lies in
every superkey; hence a superkey is determined by its part `R` among the attributes occurring on
right-hand sides (at most the input size many), being `R` together with all other attributes.
Whether such a set is a superkey (its closure contains every right-hand-side attribute), and
whether it is a key (no attribute of `R` can be dropped; dropping any other attribute loses it
from the closure), is decided in polynomial time by attribute closures on the listed attributes.
So the parts `R` of keys containing the attributes `A` form a certificate of polynomial size.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **THIRD NORMAL FORM TEST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted thirdNormalFormTest_mem_NP :
    thirdNormalFormTestDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to THIRD NORMAL FORM TEST.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Jou and Fischer (1982). -/
public theorem_wanted satDec_polyManyOneRed_thirdNormalFormTest :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec thirdNormalFormTestDec

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
