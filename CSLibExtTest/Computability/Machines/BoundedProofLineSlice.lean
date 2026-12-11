/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BoundedProofLineSlice
public meta import CSLibExt.Computability.Machines.BoundedProofLineSlice

open ProofSlice
#guard trim [(4,{2}),(3,{1}),(2,{1}),(2,∅)] {4} == ([(4,{2}),(2,{1})],{1})
#guard trim [(1,{0})] (∅ : Finset Nat) == ([],∅)
