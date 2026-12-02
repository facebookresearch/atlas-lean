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
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A119563

Source: https://oeis.org/A119563
Attribution: Cino Hilliard (2006).

-/

@[expose] public section
open Nat
namespace OpenConjectures.NumberTheory.OeisA119563
/-- The adjusted sum of the corresponding Fermat and Mersenne expressions. -/
def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 2 ^ n - 1
/-- Infinitely many terms of the adjusted Fermat–Mersenne sum are prime. -/
def fermatMersennePrimesInfinite : Prop := {n : ℕ | Nat.Prime (a n)}.Infinite
end OpenConjectures.NumberTheory.OeisA119563
