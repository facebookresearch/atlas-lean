/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen

open Filter Polynomial MetaMathlibExt MetaMathlibExt.PartitionsModPrimeJensen

-- Parts `≡ 1 (mod 3)`, degree two: the quadratic Jensen polynomials of `b_{1,3}(n)` are
-- eventually real-rooted.
open scoped Classical in
example : ∀ᶠ n in atTop,
    (∑ j ∈ Finset.range 3, C (((2 : ℕ).choose j : ℝ) *
        ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
          ∀ i ∈ π.parts, i % 3 = 1).card : ℝ)) * X ^ j).roots.card =
      (∑ j ∈ Finset.range 3, C (((2 : ℕ).choose j : ℝ) *
        ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
          ∀ i ∈ π.parts, i % 3 = 1).card : ℝ)) * X ^ j).natDegree :=
  eventually_jensen_hyperbolic_partitions_parts_mod (p := 3) (a := 1)
    (by decide) le_rfl (by decide) (d := 2) (by norm_num)

-- Parts `≡ 2 (mod 5)`, degree three: cubic Jensen polynomials of `b_{2,5}(n)` are eventually
-- real-rooted.
open scoped Classical in
example : ∀ᶠ n in atTop,
    (∑ j ∈ Finset.range 4, C (((3 : ℕ).choose j : ℝ) *
        ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
          ∀ i ∈ π.parts, i % 5 = 2).card : ℝ)) * X ^ j).roots.card =
      (∑ j ∈ Finset.range 4, C (((3 : ℕ).choose j : ℝ) *
        ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
          ∀ i ∈ π.parts, i % 5 = 2).card : ℝ)) * X ^ j).natDegree :=
  eventually_jensen_hyperbolic_partitions_parts_mod (p := 5) (a := 2)
    (by decide) (by decide) (by decide) (d := 3) (by norm_num)
