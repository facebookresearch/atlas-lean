/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
import Mathlib

/-! # Separate the twenty-four class-number-one quaternion order forms by two norm shells -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def coef (i : Fin 24) (j : Fin 6) : ℤ :=
  (![(![1, 1, 1, 1, -1, -1] : Fin 6 → ℤ), (![1, 1, 1, 0, 0, -1] : Fin 6 → ℤ),
        (![1, 1, 1, 0, 0, 0] : Fin 6 → ℤ), (![1, 1, 2, 1, -1, -1] : Fin 6 → ℤ),
        (![1, 1, 2, 0, 0, -1] : Fin 6 → ℤ), (![1, 1, 2, -1, 1, 0] : Fin 6 → ℤ),
        (![1, 1, 2, 0, -1, 0] : Fin 6 → ℤ), (![1, 1, 3, -1, -1, 1] : Fin 6 → ℤ),
        (![1, 1, 2, 0, 0, 0] : Fin 6 → ℤ), (![1, 1, 3, -1, -1, 0] : Fin 6 → ℤ),
        (![1, 2, 2, 2, 1, 1] : Fin 6 → ℤ), (![1, 2, 2, -2, 0, 0] : Fin 6 → ℤ),
        (![1, 1, 4, 0, 0, 1] : Fin 6 → ℤ), (![1, 2, 2, -1, 1, -1] : Fin 6 → ℤ),
        (![1, 1, 3, 0, 0, 0] : Fin 6 → ℤ), (![1, 2, 2, 1, 0, -1] : Fin 6 → ℤ),
        (![2, 2, 2, 2, -2, -2] : Fin 6 → ℤ), (![1, 2, 2, 0, 0, 0] : Fin 6 → ℤ),
        (![1, 1, 5, -1, 1, 0] : Fin 6 → ℤ), (![1, 2, 3, 2, 1, 0] : Fin 6 → ℤ),
        (![1, 2, 3, -2, 0, 0] : Fin 6 → ℤ), (![1, 2, 3, 0, 1, 0] : Fin 6 → ℤ),
        (![2, 2, 2, 0, 0, -2] : Fin 6 → ℤ), (![1, 3, 3, -2, -1, 1] : Fin 6 → ℤ)]
      i)
    j

private def form (i : Fin 24) (x y z : ℤ) : ℤ :=
  coef i 0 * x ^ 2 + coef i 1 * y ^ 2 + coef i 2 * z ^ 2 + coef i 3 * y * z +
      coef i 4 * x * z +
    coef i 5 * x * y

private def axis : List ℤ :=
  (List.range 17).map (fun j : ℕ ↦ (j : ℤ) - 8)

private def slice (i : Fin 24) (x : ℤ) : List ℤ :=
  axis.flatMap (fun y ↦ axis.map (fun z ↦ form i x y z))

private def shell (i : Fin 24) (n : ℕ) : ℕ :=
  (axis.map (fun x ↦ (slice i x).count (n : ℤ))).sum

private def firstAt (m : ℕ) (i j : Fin 24) : Bool :=
  decide (i.val < j.val) && decide (shell i m ≠ shell j m) &&
    (List.range (m - 1)).all (fun d ↦ decide (shell i (d + 1) = shell j (d + 1)))

private def sep (a b : ℕ) : Bool :=
  (List.finRange 24).all
    (fun i ↦
      (List.finRange 24).all
        (fun j ↦ decide (i = j ∨ shell i a ≠ shell j a ∨ shell i b ≠ shell j b)))

private theorem bound0 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 0 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (1) * z ^ 2 + (1) * y * z + (-1) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (-4) * z), sq_nonneg (20 * y + (8) * z),
    sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (-4) * y + (-4) * z) ^ 2 + (20 * y + (8) * z) ^ 2 + 336 * z ^ 2 by
      positivity]

private theorem bound1 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 1 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (1) * z ^ 2 + (0) * y * z + (0) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (0) * z), sq_nonneg (20 * y + (0) * z),
    sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (-4) * y + (0) * z) ^ 2 + (20 * y + (0) * z) ^ 2 + 720 * z ^ 2 by
      positivity]

private theorem bound2 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 2 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (1) * z ^ 2 + (0) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (36 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (0) * z) ^ 2 + (36 * y + (0) * z) ^ 2 + 1296 * z ^ 2 by
      positivity]

private theorem bound3 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 3 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (2) * z ^ 2 + (1) * y * z + (-1) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (-4) * z), sq_nonneg (20 * y + (8) * z),
    sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (-4) * y + (-4) * z) ^ 2 + (20 * y + (8) * z) ^ 2 + 1296 * z ^ 2 by
      positivity]

private theorem bound4 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 4 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (2) * z ^ 2 + (0) * y * z + (0) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (0) * z), sq_nonneg (20 * y + (0) * z),
    sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (-4) * y + (0) * z) ^ 2 + (20 * y + (0) * z) ^ 2 + 1680 * z ^ 2 by
      positivity]

private theorem bound5 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 5 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (2) * z ^ 2 + (-1) * y * z + (1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (4) * z), sq_nonneg (36 * y + (-24) * z),
    sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (4) * z) ^ 2 + (36 * y + (-24) * z) ^ 2 + 1872 * z ^ 2 by
      positivity]

private theorem bound6 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 6 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (2) * z ^ 2 + (0) * y * z + (-1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (-4) * z), sq_nonneg (36 * y + (0) * z),
    sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (-4) * z) ^ 2 + (36 * y + (0) * z) ^ 2 + 2448 * z ^ 2 by
      positivity]

private theorem bound7 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 7 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (3) * z ^ 2 + (-1) * y * z + (-1) * x * z +
          (1) * x * y)
  nlinarith [sq_nonneg (6 * x + (4) * y + (-4) * z), sq_nonneg (20 * y + (-8) * z),
    sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (4) * y + (-4) * z) ^ 2 + (20 * y + (-8) * z) ^ 2 + 2256 * z ^ 2 by
      positivity]

private theorem bound8 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 8 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (2) * z ^ 2 + (0) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (36 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (0) * z) ^ 2 + (36 * y + (0) * z) ^ 2 + 3024 * z ^ 2 by
      positivity]

private theorem bound9 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 9 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (3) * z ^ 2 + (-1) * y * z + (-1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (-4) * z), sq_nonneg (36 * y + (-24) * z),
    sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (-4) * z) ^ 2 + (36 * y + (-24) * z) ^ 2 + 3600 * z ^ 2
      by positivity]

private theorem bound10 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 10 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (2) * y * z + (1) * x * z +
          (1) * x * y)
  nlinarith [sq_nonneg (6 * x + (4) * y + (4) * z), sq_nonneg (68 * y + (32) * z),
    sq_nonneg z,
    show 0 ≤ 68 * (6 * x + (4) * y + (4) * z) ^ 2 + (68 * y + (32) * z) ^ 2 + 3600 * z ^ 2 by
      positivity]

private theorem bound11 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 11 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (-2) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (84 * y + (-48) * z),
    sq_nonneg z,
    show 0 ≤ 84 * (6 * x + (0) * y + (0) * z) ^ 2 + (84 * y + (-48) * z) ^ 2 + 4752 * z ^ 2 by
      positivity]

private theorem bound12 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 12 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (4) * z ^ 2 + (0) * y * z + (0) * x * z +
          (1) * x * y)
  nlinarith [sq_nonneg (6 * x + (4) * y + (0) * z), sq_nonneg (20 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 20 * (6 * x + (4) * y + (0) * z) ^ 2 + (20 * y + (0) * z) ^ 2 + 3600 * z ^ 2 by
      positivity]

private theorem bound13 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 13 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (-1) * y * z + (1) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (4) * z), sq_nonneg (68 * y + (-8) * z),
    sq_nonneg z,
    show 0 ≤ 68 * (6 * x + (-4) * y + (4) * z) ^ 2 + (68 * y + (-8) * z) ^ 2 + 4560 * z ^ 2 by
      positivity]

private theorem bound14 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 14 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (3) * z ^ 2 + (0) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (36 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (0) * z) ^ 2 + (36 * y + (0) * z) ^ 2 + 4752 * z ^ 2 by
      positivity]

private theorem bound15 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 15 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (1) * y * z + (0) * x * z +
          (-1) * x * y)
  nlinarith [sq_nonneg (6 * x + (-4) * y + (0) * z), sq_nonneg (68 * y + (24) * z),
    sq_nonneg z,
    show 0 ≤ 68 * (6 * x + (-4) * y + (0) * z) ^ 2 + (68 * y + (24) * z) ^ 2 + 5136 * z ^ 2 by
      positivity]

private theorem bound16 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 16 x y z := by
  change
    _ ≤
      4 *
        ((2 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (2) * y * z + (-2) * x * z +
          (-2) * x * y)
  nlinarith [sq_nonneg (14 * x + (-8) * y + (-8) * z), sq_nonneg (132 * y + (48) * z),
    sq_nonneg z,
    show
      0 ≤ 132 * (14 * x + (-8) * y + (-8) * z) ^ 2 + (132 * y + (48) * z) ^ 2 + 15120 * z ^ 2
      by positivity]

private theorem bound17 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 17 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (0) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (84 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 84 * (6 * x + (0) * y + (0) * z) ^ 2 + (84 * y + (0) * z) ^ 2 + 7056 * z ^ 2 by
      positivity]

private theorem bound18 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 18 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (1) * y ^ 2 + (5) * z ^ 2 + (-1) * y * z + (1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (4) * z), sq_nonneg (36 * y + (-24) * z),
    sq_nonneg z,
    show 0 ≤ 36 * (6 * x + (0) * y + (4) * z) ^ 2 + (36 * y + (-24) * z) ^ 2 + 7056 * z ^ 2 by
      positivity]

private theorem bound19 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 19 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (3) * z ^ 2 + (2) * y * z + (1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (4) * z), sq_nonneg (84 * y + (48) * z),
    sq_nonneg z,
    show 0 ≤ 84 * (6 * x + (0) * y + (4) * z) ^ 2 + (84 * y + (48) * z) ^ 2 + 7440 * z ^ 2 by
      positivity]

private theorem bound20 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 20 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (3) * z ^ 2 + (-2) * y * z + (0) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (0) * z), sq_nonneg (84 * y + (-48) * z),
    sq_nonneg z,
    show 0 ≤ 84 * (6 * x + (0) * y + (0) * z) ^ 2 + (84 * y + (-48) * z) ^ 2 + 8784 * z ^ 2 by
      positivity]

private theorem bound21 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 21 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (2) * y ^ 2 + (3) * z ^ 2 + (0) * y * z + (1) * x * z +
          (0) * x * y)
  nlinarith [sq_nonneg (6 * x + (0) * y + (4) * z), sq_nonneg (84 * y + (0) * z), sq_nonneg z,
    show 0 ≤ 84 * (6 * x + (0) * y + (4) * z) ^ 2 + (84 * y + (0) * z) ^ 2 + 9744 * z ^ 2 by
      positivity]

private theorem bound22 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 22 x y z := by
  change
    _ ≤
      4 *
        ((2 : ℤ) * x ^ 2 + (2) * y ^ 2 + (2) * z ^ 2 + (0) * y * z + (0) * x * z +
          (-2) * x * y)
  nlinarith [sq_nonneg (14 * x + (-8) * y + (0) * z), sq_nonneg (132 * y + (0) * z),
    sq_nonneg z,
    show 0 ≤ 132 * (14 * x + (-8) * y + (0) * z) ^ 2 + (132 * y + (0) * z) ^ 2 + 25872 * z ^ 2
      by positivity]

private theorem bound23 (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form 23 x y z := by
  change
    _ ≤
      4 *
        ((1 : ℤ) * x ^ 2 + (3) * y ^ 2 + (3) * z ^ 2 + (-2) * y * z + (-1) * x * z +
          (1) * x * y)
  nlinarith [sq_nonneg (6 * x + (4) * y + (-4) * z), sq_nonneg (116 * y + (-32) * z),
    sq_nonneg z,
    show
      0 ≤ 116 * (6 * x + (4) * y + (-4) * z) ^ 2 + (116 * y + (-32) * z) ^ 2 + 12432 * z ^ 2
      by positivity]

private theorem boundC (i : Fin 24) (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form i x y z := by
  fin_cases i
  · exact bound0 x y z
  · exact bound1 x y z
  · exact bound2 x y z
  · exact bound3 x y z
  · exact bound4 x y z
  · exact bound5 x y z
  · exact bound6 x y z
  · exact bound7 x y z
  · exact bound8 x y z
  · exact bound9 x y z
  · exact bound10 x y z
  · exact bound11 x y z
  · exact bound12 x y z
  · exact bound13 x y z
  · exact bound14 x y z
  · exact bound15 x y z
  · exact bound16 x y z
  · exact bound17 x y z
  · exact bound18 x y z
  · exact bound19 x y z
  · exact bound20 x y z
  · exact bound21 x y z
  · exact bound22 x y z
  · exact bound23 x y z

private theorem axisC (x : ℤ) : x ∈ axis ↔ -8 ≤ x ∧ x ≤ 8 := by
  unfold axis; constructor
  · intro h; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h; have h0 := List.mem_range.mp hn; omega
  · rintro ⟨l, h⟩; refine List.mem_map.mpr ⟨(x + 8).toNat, List.mem_range.mpr (by
    omega), ?_⟩
    omega

private theorem axisSum {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    (axis.map f).sum = ∑ x ∈ Icc (-8 : ℤ) 8, f x := by
  have hnd : axis.Nodup := by decide
  have ht : axis.toFinset = Icc (-8 : ℤ) 8 := by
    ext x; simp [axisC]
  rw [← ht, List.sum_toFinset _ hnd]

private theorem countMap {α : Type*} (l : List α) (h : α → ℤ) (n : ℤ) :
    (l.map h).count n = (l.map (fun a ↦ if h a = n then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases e : h a = n <;> simp [ih, e, add_comm]

private theorem boxC (i : Fin 24) (x y z : ℤ) (h : form i x y z ≤ 16) :
    x ∈ axis ∧ y ∈ axis ∧ z ∈ axis := by
  have b := boundC i x y z
  rw [axisC, axisC, axisC]; constructor
  · constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
  · constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

private theorem fullC (i : Fin 24) (n : ℕ) (hn : n ≤ 16) :
    Set.encard {v : ℤ × ℤ × ℤ | form i v.1 v.2.1 v.2.2 = n} = shell i n := by
  have hs : {v : ℤ × ℤ × ℤ | form i v.1 v.2.1 v.2.2 = n} =
      ↑((Icc (-8 : ℤ) 8 ×ˢ Icc (-8 : ℤ) 8 ×ˢ Icc (-8 : ℤ) 8).filter
        (fun v ↦ form i v.1 v.2.1 v.2.2 = n)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, coe_filter, mem_product, mem_Icc]
    constructor
    · intro e
      obtain ⟨hx, hy, hz⟩ := boxC i x y z (by rw [e]; exact_mod_cast hn)
      rw [axisC] at hx hy hz; exact ⟨⟨hx, hy, hz⟩, e⟩
    · exact fun h ↦ h.2
  rw [hs, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  unfold shell slice
  rw [card_filter, sum_product, axisSum]
  refine sum_congr rfl (fun x _ ↦ ?_)
  rw [sum_product, List.count_flatMap, axisSum]
  refine sum_congr rfl (fun y _ ↦ ?_)
  simp only [Function.comp_apply]
  rw [countMap, axisSum]

private def freq (xs : List ℤ) : Array ℕ :=
  xs.foldl (fun a z ↦ if 0 ≤ z ∧ z ≤ 16 then a.modify z.toNat (fun n ↦ n + 1) else a)
    (Array.replicate 17 0)

private def numsG0 : Array ℕ :=
  #[1, 12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12]

private def numsG1 : Array ℕ :=
  #[1, 8, 12, 6, 20, 24, 0, 24, 36, 8, 24, 24, 18, 48, 24, 0, 44]

private def numsG2 : Array ℕ :=
  #[1, 6, 12, 8, 6, 24, 24, 0, 12, 30, 24, 24, 8, 24, 48, 0, 6]

private def numsG3 : Array ℕ :=
  #[1, 6, 6, 12, 18, 0, 12, 24, 18, 18, 6, 24, 24, 24, 12, 8, 42]

private def numsG4 : Array ℕ :=
  #[1, 6, 2, 18, 6, 12, 12, 12, 2, 42, 0, 24, 18, 12, 12, 48, 6]

private def numsG5 : Array ℕ :=
  #[1, 4, 12, 0, 20, 8, 10, 8, 28, 4, 32, 16, 0, 8, 40, 8, 52]

private def numsG6 : Array ℕ :=
  #[1, 4, 8, 8, 8, 16, 8, 2, 24, 20, 8, 16, 24, 16, 4, 16, 16]

private def numsG7 : Array ℕ :=
  #[1, 6, 0, 12, 12, 12, 0, 24, 6, 18, 0, 12, 24, 36, 0, 24, 12]

private def numsG8 : Array ℕ :=
  #[1, 4, 6, 8, 12, 8, 8, 16, 6, 12, 24, 8, 24, 24, 0, 16, 12]

private def numsG9 : Array ℕ :=
  #[1, 4, 4, 8, 4, 24, 0, 8, 4, 20, 10, 24, 8, 8, 8, 40, 4]

private def numsG10 : Array ℕ :=
  #[1, 2, 10, 4, 10, 2, 16, 4, 26, 10, 0, 12, 20, 4, 36, 0, 26]

private def numsG11 : Array ℕ :=
  #[1, 2, 6, 12, 2, 0, 18, 12, 6, 14, 12, 12, 12, 0, 12, 36, 2]

private def numsG12 : Array ℕ :=
  #[1, 6, 0, 6, 8, 12, 0, 24, 12, 6, 0, 24, 6, 24, 0, 0, 20]

private def numsG13 : Array ℕ :=
  #[1, 2, 8, 2, 16, 4, 0, 8, 28, 2, 16, 8, 14, 8, 16, 0, 36]

private def numsG14 : Array ℕ :=
  #[1, 4, 4, 2, 12, 16, 0, 8, 20, 4, 8, 8, 10, 32, 8, 0, 28]

private def numsG15 : Array ℕ :=
  #[1, 2, 6, 8, 6, 8, 4, 8, 18, 10, 4, 20, 16, 0, 12, 16, 14]

private def numsG16 : Array ℕ :=
  #[1, 0, 12, 0, 6, 0, 24, 0, 12, 0, 24, 0, 8, 0, 48, 0, 6]

private def numsG17 : Array ℕ :=
  #[1, 2, 4, 8, 6, 8, 8, 0, 12, 10, 8, 24, 8, 8, 16, 0, 6]

private def numsG18 : Array ℕ :=
  #[1, 4, 4, 0, 4, 16, 0, 16, 4, 12, 8, 16, 0, 24, 0, 0, 4]

private def numsG19 : Array ℕ :=
  #[1, 2, 2, 12, 2, 8, 4, 8, 2, 24, 4, 8, 12, 12, 0, 24, 2]

private def numsG20 : Array ℕ :=
  #[1, 2, 2, 8, 10, 0, 4, 12, 10, 6, 2, 16, 16, 8, 4, 4, 26]

private def numsG21 : Array ℕ :=
  #[1, 2, 2, 8, 2, 12, 4, 8, 2, 10, 0, 22, 8, 12, 8, 8, 2]

private def numsG22 : Array ℕ :=
  #[1, 0, 8, 0, 12, 0, 6, 0, 20, 0, 24, 0, 0, 0, 24, 0, 36]

private def numsG23 : Array ℕ :=
  #[1, 2, 0, 8, 4, 12, 0, 2, 8, 10, 0, 16, 8, 12, 0, 16, 8]

private def nums (n : ℕ) : ℕ :=
  let bank : Fin 24 → Array ℕ :=
    ![numsG0, numsG1, numsG2, numsG3, numsG4, numsG5, numsG6, numsG7, numsG8, numsG9, numsG10,
      numsG11, numsG12, numsG13, numsG14, numsG15, numsG16, numsG17, numsG18, numsG19,
      numsG20, numsG21, numsG22, numsG23];
  (bank (Fin.ofNat 24 (n / 17)))[n % 17]!

private theorem sc0 : ∀ n : Fin 17, shell 0 n.val = nums (0 * 17 + n.val) := by decide +kernel

private theorem sc1 : ∀ n : Fin 17, shell 1 n.val = nums (1 * 17 + n.val) := by decide +kernel

private theorem sc2 : ∀ n : Fin 17, shell 2 n.val = nums (2 * 17 + n.val) := by decide +kernel

private theorem sc3 : ∀ n : Fin 17, shell 3 n.val = nums (3 * 17 + n.val) := by decide +kernel

private theorem sc4 : ∀ n : Fin 17, shell 4 n.val = nums (4 * 17 + n.val) := by decide +kernel

private theorem sc5 : ∀ n : Fin 17, shell 5 n.val = nums (5 * 17 + n.val) := by decide +kernel

private theorem sc6 : ∀ n : Fin 17, shell 6 n.val = nums (6 * 17 + n.val) := by decide +kernel

private theorem sc7 : ∀ n : Fin 17, shell 7 n.val = nums (7 * 17 + n.val) := by decide +kernel

private theorem sc8 : ∀ n : Fin 17, shell 8 n.val = nums (8 * 17 + n.val) := by decide +kernel

private theorem sc9 : ∀ n : Fin 17, shell 9 n.val = nums (9 * 17 + n.val) := by decide +kernel

private theorem sc10 : ∀ n : Fin 17, shell 10 n.val = nums (10 * 17 + n.val) := by
  decide +kernel

private theorem sc11 : ∀ n : Fin 17, shell 11 n.val = nums (11 * 17 + n.val) := by
  decide +kernel

private theorem sc12 : ∀ n : Fin 17, shell 12 n.val = nums (12 * 17 + n.val) := by
  decide +kernel

private theorem sc13 : ∀ n : Fin 17, shell 13 n.val = nums (13 * 17 + n.val) := by
  decide +kernel

private theorem sc14 : ∀ n : Fin 17, shell 14 n.val = nums (14 * 17 + n.val) := by
  decide +kernel

private theorem sc15 : ∀ n : Fin 17, shell 15 n.val = nums (15 * 17 + n.val) := by
  decide +kernel

private theorem sc16 : ∀ n : Fin 17, shell 16 n.val = nums (16 * 17 + n.val) := by
  decide +kernel

private theorem sc17 : ∀ n : Fin 17, shell 17 n.val = nums (17 * 17 + n.val) := by
  decide +kernel

private theorem sc18 : ∀ n : Fin 17, shell 18 n.val = nums (18 * 17 + n.val) := by
  decide +kernel

private theorem sc19 : ∀ n : Fin 17, shell 19 n.val = nums (19 * 17 + n.val) := by
  decide +kernel

private theorem sc20 : ∀ n : Fin 17, shell 20 n.val = nums (20 * 17 + n.val) := by
  decide +kernel

private theorem sc21 : ∀ n : Fin 17, shell 21 n.val = nums (21 * 17 + n.val) := by
  decide +kernel

private theorem sc22 : ∀ n : Fin 17, shell 22 n.val = nums (22 * 17 + n.val) := by
  decide +kernel

private theorem sc23 : ∀ n : Fin 17, shell 23 n.val = nums (23 * 17 + n.val) := by
  decide +kernel

private theorem sc (i : Fin 24) (n : ℕ) (hn : n ≤ 16) : shell i n = nums (i.val * 17 + n) := by
  let m : Fin 17 := ⟨n, by omega⟩; fin_cases i
  · exact sc0 m
  · exact sc1 m
  · exact sc2 m
  · exact sc3 m
  · exact sc4 m
  · exact sc5 m
  · exact sc6 m
  · exact sc7 m
  · exact sc8 m
  · exact sc9 m
  · exact sc10 m
  · exact sc11 m
  · exact sc12 m
  · exact sc13 m
  · exact sc14 m
  · exact sc15 m
  · exact sc16 m
  · exact sc17 m
  · exact sc18 m
  · exact sc19 m
  · exact sc20 m
  · exact sc21 m
  · exact sc22 m
  · exact sc23 m

private def firstT (m : ℕ) (i j : Fin 24) : Bool :=
  decide (i.val < j.val) && decide (nums (i.val * 17 + m) ≠ nums (j.val * 17 + m)) &&
    (List.range (m - 1)).all
      (fun d ↦ decide (nums (i.val * 17 + (d + 1)) = nums (j.val * 17 + (d + 1))))

private theorem eqF (m : ℕ) (hm : m ≤ 16) (i j : Fin 24) : firstAt m i j = firstT m i j := by
  have eq :
    (List.range (m - 1)).all (fun d ↦ decide (shell i (d + 1) = shell j (d + 1))) =
      (List.range (m - 1)).all
        (fun d ↦ decide (nums (i.val * 17 + (d + 1)) = nums (j.val * 17 + (d + 1)))) := by
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h d hd; have lim := List.mem_range.mp hd;
      rw [← sc i (d + 1) (by omega), ← sc j (d + 1) (by omega)]; exact h d hd
    · intro h d hd; have lim := List.mem_range.mp hd;
      rw [sc i (d + 1) (by omega), sc j (d + 1) (by omega)]; exact h d hd
  unfold firstAt firstT; rw [eq, sc i m hm, sc j m hm]

private def sepT (a b : ℕ) : Bool :=
  (List.finRange 24).all
    (fun i ↦
      (List.finRange 24).all
        (fun j ↦
          decide
            (i = j ∨
              nums (i.val * 17 + a) ≠ nums (j.val * 17 + a) ∨
                nums (i.val * 17 + b) ≠ nums (j.val * 17 + b))))

private theorem eqS (a b : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) : sep a b = sepT a b := by
  unfold sep sepT; simp only [sc _ a ha, sc _ b hb]

private theorem countsC :
    ∀ n : Fin 4,
      ((Finset.univ : Finset (Fin 24 × Fin 24)).filter
            (fun v ↦ firstT (n.val + 1) v.1 v.2 = true)).card =
        ![214, 54, 7, 1] n :=
  by decide +kernel

private theorem cmpS :
    (∀ a : Fin 16, sepT (a.val + 1) (a.val + 1) = false) ∧
      ∀ a b : Fin 16,
        a.val < b.val →
          (sepT (a.val + 1) (b.val + 1) = true ↔
            (a.val + 1, b.val + 1) ∈ ([(2, 9), (5, 16), (8, 9), (9, 16)] : List (ℕ × ℕ))) :=
  by decide +kernel

/-- **Separate the twenty-four class-number-one quaternion order forms by two norm shells**

For each of the 24 integral ternary forms $Q$ attached to Brzezinski's class-number-one
definite quaternion orders over $\mathbb Z$, let $r_Q(n)$ count all integer vectors with
$Q(x,y,z)=n$. Every form satisfies $x^2+y^2+z^2\le4Q(x,y,z)$, every integer vector with
$Q(x,y,z)\le16$ lies in the box $[-8,8]^3$, and for $n\le16$ the count $r_Q(n)$ is finite and
equals the number of vectors in that box with $Q(x,y,z)=n$.

Among the 276 unordered pairs of forms, the first differing positive shell occurs at $1,2,3,4$
for $214,54,7,1$ pairs. The single pair first separated at height 4 consists of
$x^2+2y^2-2yz+3z^2$ and $x^2+xz+2y^2+3z^2$. Their first three counts are $2,2,8$, but the
fourth counts are 10 and 2. No single height from 1 through 16 separates all 24 forms.
Exactly four pairs of such heights do so: $(2,9),(5,16),(8,9),(9,16)$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=432)
author edition v1.0.7u (5 August 2026), Theorem 25.4.3 (Brzezinski) and Table 25.4.4, p. 412.
The 24 integral polynomials were checked against the rendered page. The minimal separating
heights and coefficients are derived here. -/
public theorem
  two_norm_shells_separate_the_twenty_four_class_number_one_quaternion_order_forms :
    let coef (i : Fin 24) (j : Fin 6) : ℤ :=
      (![(![1, 1, 1, 1, -1, -1] : Fin 6 → ℤ), (![1, 1, 1, 0, 0, -1] : Fin 6 → ℤ),
            (![1, 1, 1, 0, 0, 0] : Fin 6 → ℤ), (![1, 1, 2, 1, -1, -1] : Fin 6 → ℤ),
            (![1, 1, 2, 0, 0, -1] : Fin 6 → ℤ), (![1, 1, 2, -1, 1, 0] : Fin 6 → ℤ),
            (![1, 1, 2, 0, -1, 0] : Fin 6 → ℤ), (![1, 1, 3, -1, -1, 1] : Fin 6 → ℤ),
            (![1, 1, 2, 0, 0, 0] : Fin 6 → ℤ), (![1, 1, 3, -1, -1, 0] : Fin 6 → ℤ),
            (![1, 2, 2, 2, 1, 1] : Fin 6 → ℤ), (![1, 2, 2, -2, 0, 0] : Fin 6 → ℤ),
            (![1, 1, 4, 0, 0, 1] : Fin 6 → ℤ), (![1, 2, 2, -1, 1, -1] : Fin 6 → ℤ),
            (![1, 1, 3, 0, 0, 0] : Fin 6 → ℤ), (![1, 2, 2, 1, 0, -1] : Fin 6 → ℤ),
            (![2, 2, 2, 2, -2, -2] : Fin 6 → ℤ), (![1, 2, 2, 0, 0, 0] : Fin 6 → ℤ),
            (![1, 1, 5, -1, 1, 0] : Fin 6 → ℤ), (![1, 2, 3, 2, 1, 0] : Fin 6 → ℤ),
            (![1, 2, 3, -2, 0, 0] : Fin 6 → ℤ), (![1, 2, 3, 0, 1, 0] : Fin 6 → ℤ),
            (![2, 2, 2, 0, 0, -2] : Fin 6 → ℤ), (![1, 3, 3, -2, -1, 1] : Fin 6 → ℤ)]
          i)
        j
    let form (i : Fin 24) (x y z : ℤ) : ℤ :=
      coef i 0 * x ^ 2 + coef i 1 * y ^ 2 + coef i 2 * z ^ 2 + coef i 3 * y * z +
          coef i 4 * x * z +
        coef i 5 * x * y
    let axis : List ℤ := (List.range 17).map (fun j : ℕ ↦ (j : ℤ) - 8)
    let slice (i : Fin 24) (x : ℤ) : List ℤ :=
      axis.flatMap (fun y ↦ axis.map (fun z ↦ form i x y z))
    let shell (i : Fin 24) (n : ℕ) : ℕ := (axis.map (fun x ↦ (slice i x).count (n : ℤ))).sum
    let firstAt (m : ℕ) (i j : Fin 24) : Bool :=
      decide (i.val < j.val) && decide (shell i m ≠ shell j m) &&
        (List.range (m - 1)).all (fun d ↦ decide (shell i (d + 1) = shell j (d + 1)))
    let sep (a b : ℕ) : Bool :=
      (List.finRange 24).all
        (fun i ↦
          (List.finRange 24).all
            (fun j ↦ decide (i = j ∨ shell i a ≠ shell j a ∨ shell i b ≠ shell j b)))
    (∀ i x y z, x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * form i x y z) ∧
      (∀ i x y z, form i x y z ≤ 16 → x ∈ axis ∧ y ∈ axis ∧ z ∈ axis) ∧
        (∀ n : Fin 4,
            ((Finset.univ : Finset (Fin 24 × Fin 24)).filter
                  (fun v ↦ firstAt (n.val + 1) v.1 v.2 = true)).card =
              ![214, 54, 7, 1] n) ∧
          (∀ i j : Fin 24, firstAt 4 i j = true ↔ i = 20 ∧ j = 21) ∧
            (∀ j : Fin 4,
                shell 20 (j.val + 1) = ![2, 2, 8, 10] j ∧
                  shell 21 (j.val + 1) = ![2, 2, 8, 2] j) ∧
              (∀ a : Fin 16, sep (a.val + 1) (a.val + 1) = false) ∧
                (∀ a b : Fin 16,
                  a.val < b.val →
                    (sep (a.val + 1) (b.val + 1) = true ↔
                      (a.val + 1, b.val + 1) ∈
                        ([(2, 9), (5, 16), (8, 9), (9, 16)] : List (ℕ × ℕ)))) ∧
                  ∀ i (n : ℕ), n ≤ 16 →
                    Set.encard {v : ℤ × ℤ × ℤ | form i v.1 v.2.1 v.2.2 = n} = shell i n := by
  intro coef form axis slice shell firstAt sep
  refine ⟨boundC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x y z h; have b := boundC i x y z; change MetaMathlibExt.form i x y z ≤ 16 at h
    change x ∈ MetaMathlibExt.axis ∧ y ∈ MetaMathlibExt.axis ∧ z ∈ MetaMathlibExt.axis;
    rw [axisC, axisC, axisC]; constructor
    · constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
    · constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  · intro n;
    change
      ((Finset.univ : Finset (Fin 24 × Fin 24)).filter
            (fun v ↦ MetaMathlibExt.firstAt (n.val + 1) v.1 v.2 = true)).card =
        _;
    simp only [eqF (n.val + 1) (by omega)]; exact countsC n
  · intro i j; change MetaMathlibExt.firstAt 4 i j = true ↔ _; rw [eqF _ (by
    decide)]
    exact (by decide +kernel : ∀ i j : Fin 24, firstT 4 i j = true ↔ i = 20 ∧ j = 21) i j
  · intro j;
    change MetaMathlibExt.shell 20 (j.val + 1) = _ ∧ MetaMathlibExt.shell 21 (j.val + 1) = _;
    rw [sc _ _ (by omega), sc _ _ (by omega)]; fin_cases j <;> decide +kernel
  · intro a; change MetaMathlibExt.sep (a.val + 1) (a.val + 1) = false;
    rw [eqS _ _ (by omega) (by omega)]; exact cmpS.1 a
  · intro a b h; change MetaMathlibExt.sep (a.val + 1) (b.val + 1) = true ↔ _;
    rw [eqS _ _ (by omega) (by omega)]; exact cmpS.2 a b h
  · exact fullC

end MetaMathlibExt
