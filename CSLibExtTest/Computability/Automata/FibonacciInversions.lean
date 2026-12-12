/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FibonacciInversions
public meta import CSLibExt.Computability.Automata.FibonacciInversions

open FibonacciInversions
#guard pairs [true,false,true,false] == 3
#guard pairs (List.replicate 3 true ++ List.replicate 3 false) == 9
#guard (machine.eval (List.replicate 3 true ++ List.replicate 3 false)).2 == 9
#guard (machine.eval (List.replicate 7 true ++ List.replicate 10 false)).2 == 10
example : List.replicate 3 true ++ List.replicate 3 false ∈ machine.accepts :=
  (language _).2 (by decide)
example : [] ∉ machine.accepts := by rw [language]; decide
