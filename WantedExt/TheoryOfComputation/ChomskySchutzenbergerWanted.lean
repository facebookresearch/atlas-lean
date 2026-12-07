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

This module re-exports the proved statement, together with the Dyck
language definitions that moved with it, from
`MathlibExt.TheoryOfComputation.ChomskySchutzenberger`, along with its
other import `Batteries.Util.ProofWanted`.
-/
