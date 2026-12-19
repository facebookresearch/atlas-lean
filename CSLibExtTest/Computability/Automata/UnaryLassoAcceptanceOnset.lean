/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryLassoAcceptanceOnset
public meta import CSLibExt.Computability.Automata.UnaryLassoAcceptanceOnset

open LassoOnset
#guard onset {1,3} 4 (fun i : Fin 2 => i=1) == 0
#guard onset {1} 4 (fun i : Fin 2 => i=1) == 4
#guard onset {0,2} 3 (fun _ : Fin 1 => false) == 3
#guard observe {0,2} 3 (fun _ : Fin 1 => false) 10 == false
#guard ((Finset.range 4).powerset.filter (fun s => onset s 4 (fun i : Fin 2 => i=1)=3)).card == 4
