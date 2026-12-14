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
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

/-!
# OEIS A096535

Source: https://oeis.org/A096535
Attribution: Klaus Brockhaus (2006); suggested by Leroy Quet; sequence: Franklin T. Adams-Watters.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA096535Wanted
/-- Residues of the preceding two-term sum, with initial values one and one. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (a (n + 1) + a n) % (n + 2)
/-- Each natural value occurs again beyond every prescribed index. -/
def allValuesRecur : Prop :=
  ∀ (k : ℕ) (N : ℕ), ∃ i : ℕ, i > N ∧ a i = k

/-- Each natural value occurs again beyond every prescribed index.

Moved from `OpenConjectures/NumberTheory/OeisA096535`. -/
public theorem_wanted allValuesRecur_holds : allValuesRecur
end MathlibExt.NumberTheory.OeisA096535Wanted
