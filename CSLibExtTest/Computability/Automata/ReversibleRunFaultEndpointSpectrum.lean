/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ReversibleRunFaultEndpointSpectrum
public meta import CSLibExt.Computability.Automata.ReversibleRunFaultEndpointSpectrum

open RunFault
#guard pair 2 4 2 == (6,0)
#guard pair 3 2 2 == (2,1)
#guard (pair 1 5 1).1 == 0
private def steps := [Equiv.swap false true,Equiv.refl Bool]
example : let _ := domain Bool steps.length
          (Finset.univ.filter (fun h : Hist Bool steps.length =>
             check false steps h=(false,1))).card=
            2 := by
  exact (spectrum steps false false 1).trans (by decide)
