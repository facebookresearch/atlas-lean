/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

/-!
# OEIS A011545

Source: https://oeis.org/A011545
Attribution: Wolfgang Haken (1977), reported by Paolo Xausa (2023); sequence: N. J. A. Sloane.
Collision interpretation: Richard Holmes (2021), clarified by Jianing Song (2025).

-/

@[expose] public section
namespace OpenConjectures.NumberTheory.OeisA11545
/-- The nonnegative integer floor of pi times the indicated decimal scale. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Int.floor (Real.pi * (10 : ℝ) ^ n)).toNat
/-- Haken’s nonsquareness assertion for the decimal prefixes of pi. -/
def piPrefixesNonsquare : Prop :=
  ∀ n, ¬ IsSquare (a n)
end OpenConjectures.NumberTheory.OeisA11545
