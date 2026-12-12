/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.CalciumCycling
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.CalciumCyclingWanted

#check @iteratedMap

-- Admissible parameters exist: one CRU, no neighbours, unit period, maxima `1/2`, unit slopes,
-- time constants, SERCA rate and half-activation constant.
example : Admissible ⟨1, 0, 1, 1 / 2, 1 / 2, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0⟩ := by
  norm_num [Admissible]

-- The first coordinate of an update is the firing fraction, read off the bundled property.
example (p : Parameters) (hp : Admissible p) (n l : ℝ)
    (h : 0 < 1 + release p n l / p.halfActivation) :
    ((iteratedMap p hp).1 (n, l)).1 = firingFraction p n l :=
  ((iteratedMap p hp).2.1 n l h).1
