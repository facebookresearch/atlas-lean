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
public import Batteries.Util.ProofWanted

/-!
# OEIS A011545

Source: https://oeis.org/A011545
Attribution: Wolfgang Haken (1977), reported by Paolo Xausa (2023); sequence: N. J. A. Sloane.
Collision interpretation: Richard Holmes (2021), clarified by Jianing Song (2025).

Wolfgang Haken conjectured in 1977 that no term of A011545, a(n) = ⌊π·10^n⌋, is a perfect square
(OEIS A011545, comment of Paolo Xausa, 15 July 2023). The entry's collision-count property (Richard
Holmes, 2021; Jianing Song, 2025) is not stated here.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA11545Wanted
/-- ⌊π · 10^n⌋, the integer whose decimal digits are the first n + 1 decimal digits of π (OEIS
A011545's a(n)), taken in ℕ. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Int.floor (Real.pi * (10 : ℝ) ^ n)).toNat
/-- Haken's conjecture (1977; OEIS A011545): for every n, a n = ⌊π · 10^n⌋, the integer formed by
the first n + 1 decimal digits of π, is not a perfect square. -/
def piPrefixesNonsquare : Prop :=
  ∀ n, ¬ IsSquare (a n)

/-- Haken's conjecture (1977; OEIS A011545): for every n, a n = ⌊π · 10^n⌋, the integer formed by
the first n + 1 decimal digits of π, is not a perfect square.

Moved from `OpenConjectures/NumberTheory/OeisA11545`. -/
public theorem_wanted piPrefixesNonsquare_holds : piPrefixesNonsquare
end MathlibExt.NumberTheory.OeisA11545Wanted
