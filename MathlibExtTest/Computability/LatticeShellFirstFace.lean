/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.LatticeShellFirstFace
public meta import MathlibExt.Computability.LatticeShellFirstFace

open ShellFaces Finset
#guard (shell (range 3) {1} 2).card == 8
#guard (shell (range 3) {1} 0).card == 0
#guard !([1,1] ∈ shell (range 3) {1} 2)
#guard (face (range 3) {1} 0 1).card == 6
#guard (face (range 3) {1} 1 0).card == 2
