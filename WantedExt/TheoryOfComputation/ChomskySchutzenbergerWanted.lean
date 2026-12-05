/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.TheoryOfComputation.ChomskySchutzenberger

/-!
# Chomsky-Schützenberger theorem: every context-free language is a
homomorphic image of a Dyck language intersected with a regular language

This module re-exports the proved statement from
`MathlibExt.TheoryOfComputation.ChomskySchutzenberger`, along with its
other import `Batteries.Util.ProofWanted`. The proof encodes derivation
trees of a grammar as correctly bracketed words (one bracket pair per
production), intersects with a regular language checking that
adjacent brackets correspond to a valid derivation, and maps brackets
to the terminals they produce. Building the encoding grammar and the
regular side condition in Lean is a large construction.
-/
