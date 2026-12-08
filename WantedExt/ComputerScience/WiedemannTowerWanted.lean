/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.ComputerScience.WiedemannTower

@[expose] public section

namespace WiedemannTower

noncomputable section

attribute [instance] Stage.commRing Stage.algebra

end

end WiedemannTower

end
