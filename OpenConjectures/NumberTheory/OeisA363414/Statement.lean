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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Valuation growth of a Gaussian product

OEIS A363414 proposes a Type2 prime characterization and an asymptotic valuation
law. The retained statement is their combined split-prime consequence, not an
established characterization. Integer coordinates come from multiplying the
Gaussian product, so the imaginary half is exact. Zero inputs have canonical
valuation defaults; eventual definedness is made explicit in the asymptotic claim.
Original source quotes, bibliography and status evidence remain private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA363414

/-- Integer coordinates (real part, half imaginary part) of the source Gaussian product. -/
def gaussianScaledCoordinates : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let xy := gaussianScaledCoordinates n
    (xy.1 - 4 * (n + 1) * xy.2, xy.2 + (n + 1) * xy.1)

/-- Exact half imaginary part of the finite Gaussian product. -/
def gaussianProductHalfImaginary (n : ℕ) : ℤ := (gaussianScaledCoordinates n).2

/-- The proposed split-prime consequence of the Type2 characterization and valuation growth. -/
def split_prime_gaussian_valuation_asymptotic : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (∀ᶠ n in Filter.atTop, gaussianProductHalfImaginary n ≠ 0) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (padicValInt p (gaussianProductHalfImaginary n) : ℝ))
      (fun n : ℕ => (n : ℝ) / ((p : ℝ) - 1))

end OpenConjectures.NumberTheory.OeisA363414
