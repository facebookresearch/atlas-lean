/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AdjacentBlockExchangeRegularity
public meta import CSLibExt.Computability.Automata.AdjacentBlockExchangeRegularity

open BlockExchange
example : [0,1,2,3] ∈ exchange ({[0,2,1,3]} : Language Nat) {[0]} {[1]} {[2]} {[3]} :=
  ⟨[0],rfl,[1],rfl,[2],rfl,[3],rfl,rfl,rfl⟩
example : [] ∈ exchange ({[]} : Language Nat) {[]} {[]} {[]} {[]} :=
  ⟨[],rfl,[],rfl,[],rfl,[],rfl,rfl,rfl⟩
example : [0,1,2,3] ∉ exchange ({[0,1,2,3]} : Language Nat) {[0]} {[1]} {[2]} {[3]} := by
  rintro ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,im⟩; exact (by decide : [0,2,1,3] ≠ [0,1,2,3]) im
