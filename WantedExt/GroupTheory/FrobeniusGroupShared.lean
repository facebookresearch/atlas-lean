/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Compatibility import for the Kourovka Frobenius-group problems

The shared definition now lives in `MathlibExt.GroupTheory.FrobeniusGroupShared`.
This module keeps its former import path available.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.End
public import MathlibExt.GroupTheory.FrobeniusGroupShared

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusGroupShared


end MathlibExt.GroupTheory.FrobeniusGroupShared
