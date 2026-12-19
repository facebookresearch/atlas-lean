/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PrefixCatalogueAntichainInventory
public meta import MathlibExt.Combinatorics.Words.PrefixCatalogueAntichainInventory

open PrefixOffers Trie
private def t := node (some 1) (node (some 0) empty empty) (node (some 3) empty empty)
#guard offer t [false] == some 0
#guard offer t [true,false] == none
example : poly t=Polynomial.X+(1+1)*(Polynomial.X^3+1) := by
  simp only [t,poly,Option.elim_some,pow_one,pow_zero,mul_one]
example : ∃ p : Pick t,(read t p).1={[false],[true]} :=
  ⟨.inr (.inl ⟨0,rfl⟩,.inl ⟨3,rfl⟩),by decide⟩
