/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BINARY CONSTRAINT SATISFACTION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), CONSTRAINT SATISFACTION; R. Dechter, *Constraint Processing* (2003).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BinaryCspDefs
public import CSLibExt.Complexity.NPComplete.BinaryCsp

/-!
# BINARY CONSTRAINT SATISFACTION is NP-complete

Variables with finite explicit domains, and binary constraints given by lists of allowed value
pairs. The question is whether there is an assignment giving every variable a value in its
domain and satisfying every constraint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module re-exports the remaining half of NP-completeness described in `WantedExt/README.md`,
a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`), proved in `CSLibExt.Complexity.NPComplete.BinaryCsp`. It also
re-exports its other imports `Batteries.Util.ProofWanted`, `CSLibExt.Computability.CookLevin`,
`CSLibExt.Computability.Complexity.Defs` and `CSLibExt.Complexity.NPComplete.BinaryCspDefs`.
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Computability.Complexity.Karp.BinaryCspVerify`.
-/
