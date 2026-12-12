/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Physics.LocalEntropyBalance

@[expose] public section

namespace WantedExt.Physics

open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

end WantedExt.Physics
