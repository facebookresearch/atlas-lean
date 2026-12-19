/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PermutationNeighborhoodTrap
public meta import MathlibExt.Complexity.PermutationNeighborhoodTrap

open PermTrap
example : (trapped ({0,1}:Finset (Fin 3)) {0,2}).card = 2 := by decide
example : (trapped ({0,1}:Finset (Fin 3)) {2}).card = 0 := by decide
example := count ({0}:Finset (Fin 3)) {1,2} 2
