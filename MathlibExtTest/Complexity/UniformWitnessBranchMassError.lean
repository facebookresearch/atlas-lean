/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.UniformWitnessBranchMassError
public meta import MathlibExt.Complexity.UniformWitnessBranchMassError

open BranchMass Tree
private def fair := fork (1/3) leaf (fork (1/2) leaf leaf)
#guard loss fair 3 == 0
#guard budget fair == 0
#guard loss (fork 0 leaf leaf) 2 == 2
#guard loss (uniform (fork 0 leaf (fork 1 leaf leaf))) 3 == 0
