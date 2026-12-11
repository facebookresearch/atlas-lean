/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TropicalPrincipalPolytopes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The balanced four-leaf tree and the extreme-clade formula -/

namespace Phylogenetics.TropicalPCA

-- The two cherries are the two fibers of the first Boolean coordinate.
private def cherries (a b : Bool × Bool) : ℝ :=
  if a = b then 0 else if a.1 = b.1 then 1 else 2

example (a b : Bool × Bool) : cherries a b = cherries b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [cherries, h, Ne.symm h, eq_comm b.1 a.1]

example (a b c : Bool × Bool) : cherries a b ≤ max (cherries a c) (cherries c b) := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases c with ⟨c₁, c₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
    norm_num [cherries]

private theorem cherries_minimum (a : Bool × Bool) : leafMinimum cherries a = 1 := by
  have hne : (a.1, !a.2) ≠ a := by rcases a with ⟨a,b⟩; cases b <;> simp
  apply le_antisymm
  · have h := (le_leafMinimum_iff cherries a _).mp le_rfl _ hne
    simpa [cherries, Ne.symm hne] using h
  · refine (le_leafMinimum_iff ..).mpr fun b hb => ?_
    simp only [cherries, if_neg hb.symm]
    split <;> norm_num

-- The clade formula is constant on *all* off-diagonal entries of this ultrametric.
example (a b : Bool × Bool) : cladeProjection cherries a b = 1 := by
  simp [cladeProjection, cherries_minimum]

-- Thus even up to a common additive constant it does not fix this input.
example : ¬ ∃ c : ℝ, ∀ a b, a ≠ b →
    cherries a b = cladeProjection cherries a b + c := by
  rintro ⟨c, hc⟩
  have h₁ := hc (false, false) (false, true) (by decide)
  have h₂ := hc (false, false) (true, true) (by decide)
  norm_num [cherries, cladeProjection, cherries_minimum] at h₁ h₂
  linarith

end Phylogenetics.TropicalPCA
