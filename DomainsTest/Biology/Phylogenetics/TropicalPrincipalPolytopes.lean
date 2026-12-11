/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TropicalPrincipalPolytopes
import MathlibExt.Geometry.Tropical.PolytopeProjection
import Mathlib.Data.Fintype.Prod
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
  · by_cases hg : a.1 = b.1
    · simp [cherries, h, Ne.symm h, hg]
    · simp [cherries, h, Ne.symm h, hg, Ne.symm hg]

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
    simp only [cherries, ite_eq_right hb.symm]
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

open TropicalPolytope

private abbrev Leaf := Bool × Bool
private abbrev Edge := DistinctPair Leaf

private def crossEdge : Edge := ⟨((false, false), (true, true)), by decide⟩
private def cherryEdge : Edge := ⟨((true, false), (true, true)), by decide⟩

private def datum (e : Edge) : ℝ := cherries e.val.1 e.val.2

-- The fixed second tree has just the first cherry; it differs from both the datum and the star.
private def family (x : Edge → ℝ) : Bool → Edge → ℝ
  | false => x
  | true => fun e => if e.val.1.1 = false ∧ e.val.2.1 = false then 1 else 2

-- Even at an exact fit, projecting a zero-direction step need not preserve the objective.
example (α : ℝ) : fittingLoss [datum] (family datum) < fittingLoss [datum]
    (family fun e =>
      projectedIterate cherries (fun _ _ _ => 0) (fun _ => α) 1 e.val.1 e.val.2) := by
  let W := family fun e =>
    projectedIterate cherries (fun _ _ _ => 0) (fun _ => α) 1 e.val.1 e.val.2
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
  norm_num [datum, cherries, crossEdge, cherryEdge] at bad

private def firstCherry : Edge := ⟨((false, false), (false, true)), by decide⟩

-- Every polytope whose vertices have been clade-projected stays a positive distance from this
-- sample, regardless of the number of vertices, directions, or step sizes that produced them.
example {K : Type*} [Fintype K] [Nonempty K] (V : K → Leaf → Leaf → ℝ) :
    1 ≤ fittingLoss [datum] (fun k => coordinates (cladeProjection (V k))) := by
  let W : K → Edge → ℝ := fun k => coordinates (cladeProjection (V k))
  let w := project W datum
  have hW (k : K) : W k crossEdge ≤ max (W k firstCherry) (W k cherryEdge) :=
    max_le ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_right ..))
  have term (k : K) (p : Edge) : weight datum (W k) + W k p ≤ w p :=
    Finset.le_sup' (fun l => weight datum (W l) + W l p) (Finset.mem_univ k)
  have hw : w crossEdge ≤ max (w firstCherry) (w cherryEdge) := by
    apply (Finset.sup'_le_iff Finset.univ_nonempty
      (fun l => weight datum (W l) + W l crossEdge)).mpr
    intro k _
    rcases le_max_iff.mp (hW k) with h | h
    · apply le_trans _ (le_max_left ..)
      linarith [term k firstCherry]
    · apply le_trans _ (le_max_right ..)
      linarith [term k cherryEdge]
  change 1 ≤ fittingLoss [datum] W
  simp only [fittingLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change 1 ≤ distance datum w
  have hdist := (distance_le_iff datum w _).mp le_rfl crossEdge
  rcases le_max_iff.mp hw with h | h
  · have hs := hdist firstCherry
    change 2 - w crossEdge - (1 - w firstCherry) ≤ distance datum w at hs
    linarith
  · have hs := hdist cherryEdge
    change 2 - w crossEdge - (1 - w cherryEdge) ≤ distance datum w at hs
    linarith

end Phylogenetics.TropicalPCA
