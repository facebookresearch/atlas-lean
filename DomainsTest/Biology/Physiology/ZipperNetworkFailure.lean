/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ZipperNetworkFailure
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the zipper network -/

@[expose] public section

namespace ZipperNetworkTest

open ZipperNetwork

private def tips : Tips := fun _ => 4

-- The two fibers overlap in projection but stop well before the opposite grip.
example : (Bond.row 1 14).isElastin tips = true ∧ (Bond.row 1 15).isElastin tips = false ∧
    (Bond.row 2 4).isElastin tips = false ∧ (Bond.row 2 5).isElastin tips = true ∧
    (Bond.oddLink 0 0).isElastin tips = false := by decide

-- Two consecutive row bonds carry exactly one hinge, in addition to the two stretches.
example : (modes {Bond.row 1 0, Bond.row 1 1}).card = 3 := by decide

-- A pair of springs without a shared pin has no angular mode.
example : (modes {Bond.row 1 0, Bond.row 2 0}).card = 2 := by decide

private noncomputable def stretch (L : ℝ) : Position := fun v =>
  EuclideanSpace.single 0 ((v.2.val : ℝ) * L)

private theorem first_length (L : ℝ) (hL : 0 ≤ L) (i : Fin 10) :
    measure (stretch L) (.inl (.row i 0)) = L := by
  simp [measure, Bond.ends, stretch, PiLp.dist_single_same, Real.dist_eq, abs_of_nonneg hL]

-- A proteoglycan just at its 0.5% limit survives. Any further extension removes it.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 0 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 0 0} ↔ L ≤ 201 / 200 := by
  have hr := first_length 1 (by norm_num) 0
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin]

-- The elastin failure limit of 200% strain corresponds to *three* times the rest length.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 1 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 1 0} ↔ L ≤ 3 := by
  have hr := first_length 1 (by norm_num) 1
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin, tips]

-- Moving the grips leaves the ungripped top row free and shifts the right grip horizontally.
example (r p : Position) (w ε : ℝ) :
    clamp r p w ε (0, 1) = p (0, 1) ∧
    clamp r p w ε (3, 0) = r (3, 0) ∧
    clamp r p w ε (4, 20) = r (4, 20) + EuclideanSpace.single 0 (ε * w) := by
  norm_num [clamp]

end ZipperNetworkTest
