/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.OppositeBlockPreimage
public meta import CSLibExt.Computability.Automata.OppositeBlockPreimage

open OppositeBlock

#guard encode [true,false,true,false] == [true,false,false,true,true,false,false,true]
#guard accepts (encode [])
#guard accepts (encode [true,false,true,false])
#guard !(accepts (encode [true,true,false]))
#guard !(accepts (encode [false,true,false]))
#guard !(accepts (encode [true,false,true]))
#guard accepts [false,false,true,false,false]
#guard !(accepts [false,false,true,false])

example (w : List Bool) (n : Nat) (h : w = (List.replicate n [true,false]).flatten) :
    ∃ xs : List Bool, xs.flatMap (fun b => if b then [true] else [false,false]) = encode w :=
  (preimage w).2 ⟨n,h⟩
