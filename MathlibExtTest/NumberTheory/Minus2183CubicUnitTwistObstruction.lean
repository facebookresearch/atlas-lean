/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Minus2183CubicUnitTwistObstruction

open MetaMathlibExt Polynomial

example : ∃ v : (AdjoinRoot (X^3-X-9 : ℤ[X]))ˣ, ¬IsSquare (v:AdjoinRoot (X^3-X-9 : ℤ[X])) := by
  obtain ⟨v,_,_,_,h,_⟩ := minus_2183_cubic_unit_twist_obstruction
  exact ⟨v,h⟩
