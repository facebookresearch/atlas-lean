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

/-! # The balanced four-leaf tree and the extreme-clade vertex step -/

namespace Phylogenetics.TropicalPCA

open TropicalPolytope

private abbrev Leaf := Bool × Bool
private abbrev Edge := DistinctPair Leaf

private theorem cherries_minimum (a : Leaf) : leafMinimum balancedFourLeafTree a = 1 := by
  have hne : (a.1, !a.2) ≠ a := by rcases a with ⟨a,b⟩; cases b <;> simp
  apply le_antisymm
  · have h := (le_leafMinimum_iff balancedFourLeafTree a _).mp le_rfl _ hne
    simpa [balancedFourLeafTree, Ne.symm hne] using h
  · refine (le_leafMinimum_iff ..).mpr fun b hb => ?_
    simp only [balancedFourLeafTree, ite_eq_right hb.symm]
    split <;> norm_num

-- Definition 13 returns a constant instead of the two-cherry ultrametric.
example (a b : Leaf) : cladeProjection balancedFourLeafTree a b = 1 := by
  simp [cladeProjection, cherries_minimum]

example : ¬ ∃ c : ℝ, ∀ a b, a ≠ b →
    balancedFourLeafTree a b = cladeProjection balancedFourLeafTree a b + c := by
  rintro ⟨c, hc⟩
  have h₁ := hc (false, false) (false, true) (by decide)
  have h₂ := hc (false, false) (true, true) (by decide)
  norm_num [balancedFourLeafTree, cladeProjection, cherries_minimum] at h₁ h₂
  linarith

private def crossEdge : Edge := ⟨((false, false), (true, true)), by decide⟩
private def cherryEdge : Edge := ⟨((true, false), (true, true)), by decide⟩
private abbrev datum := coordinates balancedFourLeafTree

-- The fixed second tree has just the first cherry; it differs from both the datum and the star.
private def family (x : Edge → ℝ) : Bool → Edge → ℝ
  | false => x
  | true => fun e => if e.val.1.1 = false ∧ e.val.2.1 = false then 1 else 2

-- Even at an exact fit, projecting a vertex with a zero direction can increase the loss.
example (α : ℝ) : fittingLoss [datum] (family datum) < fittingLoss [datum]
    (family fun e =>
      projectedIterate balancedFourLeafTree (fun _ _ _ => 0) (fun _ => α) 1 e.val.1 e.val.2) := by
  let W := family fun e =>
    projectedIterate balancedFourLeafTree (fun _ _ _ => 0) (fun _ => α) 1 e.val.1 e.val.2
  have hfix := project_generator (family datum) false
  change project (family datum) datum = datum at hfix
  have hzero : distance datum datum = 0 := (distance_eq_zero_iff ..).mpr ⟨0, fun _ => by simp⟩
  change fittingLoss [datum] (family datum) < fittingLoss [datum] W
  simp only [fittingLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hfix, hzero]
  have heq (k : Bool) : W k crossEdge = W k cherryEdge := by
    cases k
    · simp [W, family, projectedIterate, cladeProjection, cherries_minimum]
    · rfl
  have hproj : project W datum crossEdge = project W datum cherryEdge := by
    unfold project combination
    simp_rw [heq]
  apply lt_of_le_of_ne (distance_nonneg ..)
  intro h
  obtain ⟨c, hc⟩ := (distance_eq_zero_iff ..).mp h.symm
  have bad : datum crossEdge = datum cherryEdge :=
    (hc crossEdge).trans ((congrArg (· + c) hproj).trans (hc cherryEdge).symm)
  norm_num [datum, coordinates, balancedFourLeafTree, crossEdge, cherryEdge] at bad

-- Applying the named gap theorem to two vertices is stronger than strict positivity.
example (V : Bool → Leaf → Leaf → ℝ) :
    fittingLoss [datum] (fun _ : Bool => datum) + 1 ≤
      fittingLoss [datum] (fun k => coordinates (cladeProjection (V k))) := by
  obtain ⟨-, hzero, hgap⟩ := fourLeaf_extremeClade_loss_gap V
  rw [show fittingLoss [datum] (fun _ : Bool => datum) = 0 from hzero, zero_add]
  exact hgap

end Phylogenetics.TropicalPCA
