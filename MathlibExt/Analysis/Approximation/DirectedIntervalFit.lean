/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Fitting lower and upper observations with directed costs

The McShane upper-envelope construction uses only a triangle inequality if the cost is
oriented from the upper observation to the evaluation point. This also gives the optimal
weighted relaxation when lower and upper observations have different sites and weights.
-/

public section

open Set

namespace MathlibExt.Analysis.Approximation

variable {X I J : Type*} [Nonempty I] [Nonempty J]

/-- Let a real cost `d` vanish on the diagonal and satisfy the directed triangle inequality.
For nonempty lower and upper observation families, suppose each lower bound is at most each
upper bound plus the cost from the upper site to the lower site. Then the infimum of the
upper cones is the pointwise greatest real function satisfying all the bounds and having
increments from `x` to `y` at most `d x y`. No symmetry or finiteness is required. -/
theorem isGreatest_directed_interval_fit (d : X → X → ℝ) (a : I → X) (b : J → X)
    (lo : I → ℝ) (hi : J → ℝ) (hd : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (compat : ∀ i j, lo i ≤ hi j + d (b j) (a i)) :
    IsGreatest {f : X → ℝ | (∀ x y, f y ≤ f x + d x y) ∧
      (∀ i, lo i ≤ f (a i)) ∧ ∀ j, f (b j) ≤ hi j}
      (fun x => ⨅ j, hi j + d (b j) x) := by
  let F (x : X) := ⨅ j, hi j + d (b j) x
  have cone (x : X) (j : J) : F x ≤ hi j + d (b j) x := by
    obtain ⟨i⟩ := ‹Nonempty I›
    apply ciInf_le _ j
    refine ⟨lo i - d x (a i), ?_⟩
    rintro _ ⟨k, rfl⟩
    linarith [compat i k, tri (b k) x (a i)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    change F y ≤ F x + d x y
    apply sub_le_iff_le_add.mp
    change F y - d x y ≤ ⨅ j, hi j + d (b j) x
    refine le_ciInf fun j => ?_
    linarith [cone y j, tri (b j) x y]
  · intro i
    exact le_ciInf (compat i)
  · intro j
    simpa only [hd, add_zero] using cone (b j) j
  · intro f hf x
    exact le_ciInf fun j => (hf.1 (b j) x).trans (add_le_add (hf.2.2 j) le_rfl)

/-- For a real cost with zero diagonal and directed triangle inequality, the bounds at sites
`a i` and `b j` are `lo i - t * r i` and `hi j + t * s j` at radius `t`, respectively.
Assume both index types are nonempty, all pairwise rate sums are positive, and the normalized
pairwise deficits are bounded above. The least nonnegative feasible radius is the maximum
of zero and their supremum, even if no pair attains it. -/
theorem isLeast_directed_fit_radius (d : X → X → ℝ) (a : I → X) (b : J → X)
    (lo r : I → ℝ) (hi s : J → ℝ) (hd : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (hpos : ∀ i j, 0 < r i + s j)
    (hb : BddAbove (range fun ij : I × J =>
      (lo ij.1 - hi ij.2 - d (b ij.2) (a ij.1)) / (r ij.1 + s ij.2))) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ f : X → ℝ, (∀ x y, f y ≤ f x + d x y) ∧
      (∀ i, lo i - t * r i ≤ f (a i)) ∧ ∀ j, f (b j) ≤ hi j + t * s j}
      (max 0 (⨆ ij : I × J, (lo ij.1 - hi ij.2 - d (b ij.2) (a ij.1)) /
        (r ij.1 + s ij.2))) := by
  let gap (ij : I × J) := (lo ij.1 - hi ij.2 - d (b ij.2) (a ij.1)) / (r ij.1 + s ij.2)
  let t := max 0 (⨆ ij, gap ij)
  constructor
  · have h (i : I) (j : J) : lo i - t * r i ≤ hi j + t * s j + d (b j) (a i) := by
      have hle : gap (i, j) ≤ t := (le_ciSup hb (i, j)).trans (le_max_right _ _)
      have hmul : lo i - hi j - d (b j) (a i) ≤ t * (r i + s j) :=
        (div_le_iff₀ (hpos i j)).mp hle
      linarith
    exact ⟨le_max_left _ _, _, (isGreatest_directed_interval_fit d a b
      (fun i => lo i - t * r i) (fun j => hi j + t * s j) hd tri h).1⟩
  · rintro u ⟨hu, f, hcost, hlo, hhi⟩
    refine max_le hu (ciSup_le ?_)
    rintro ⟨i, j⟩
    apply (div_le_iff₀ (hpos i j)).mpr
    linarith [hlo i, hhi j, hcost (b j) (a i)]

end MathlibExt.Analysis.Approximation
