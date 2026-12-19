/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PeriodicPointsOfTwoReciprocalTwistClasses

import Mathlib

open MetaMathlibExt

example : ∃ s : List ℕ, s.length = 6 :=
  ⟨_, periodic_points_of_two_reciprocal_twist_classes.2.2.2.1 0⟩
