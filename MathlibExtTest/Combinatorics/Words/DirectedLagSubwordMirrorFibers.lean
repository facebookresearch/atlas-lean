/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.DirectedLagSubwordMirrorFibers
public meta import MathlibExt.Combinatorics.Words.DirectedLagSubwordMirrorFibers

open LagWord
example : report [true,false,false]=report [true,true,false] :=
  (identify [true,false,false] [true,true,false] rfl).2 (Or.inr rfl)
-- A third occurring symbol disallows two contradictory reverse-complement alternatives.
example (v : List (Fin 3)) (len : v.length=3)
    (obs : ∀ c : Fin 3, report (v.map (fun i => decide (i=c)))=
      report (([0,1,2] : List (Fin 3)).map (fun i => decide (i=c)))) : v=[0,1,2] := by
  symm; apply alphabet ([0,1,2] : List (Fin 3)) v len.symm _ obs
  decide
