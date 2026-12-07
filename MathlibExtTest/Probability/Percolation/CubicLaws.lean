/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Configuration.CylinderDeriv
import MathlibExt.Probability.Percolation.CubicLaws

open MeasureTheory StatMech StatMech.Lattice StatMech.Percolation StatMech.Percolation.Cubic
open scoped NNReal

namespace MathlibExtTest.Probability.Percolation.CubicLaws

private def east : Site 3 := fun i ↦ if i = 0 then 1 else 0

private lemma east_ne_zero : east ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  norm_num [east] at h0

private lemma shift_zero_east : coordShift (0 : Site 3) 0 1 = east := by
  funext i
  fin_cases i <;> decide

-- With no open bonds, the zero-length path still gives exactly the singleton cluster.
example : bondCluster (fun _ ↦ false) 0 = {(0 : Site 3)} := by
  have h : bondGraph (fun _ ↦ false) = ⊥ := by
    ext x y
    simp [bondGraph]
  ext y
  simp [bondCluster, h, eq_comm]

private def onlyBond (b : Bond) : Bool := decide (b = ((0 : Site 3), (0 : Fin 3)))

-- The same single label is used for both orientations, and no other endpoint is adjacent to 0.
example : (bondGraph onlyBond).Adj 0 east ∧ (bondGraph onlyBond).Adj east 0 ∧
    ∀ x, (bondGraph onlyBond).Adj 0 x → x = east := by
  have h : (bondGraph onlyBond).Adj 0 east := by
    rw [bondGraph, SimpleGraph.fromRel_adj]
    exact ⟨east_ne_zero.symm, Or.inl ⟨0, by simp [onlyBond], shift_zero_east.symm⟩⟩
  refine ⟨h, h.symm, ?_⟩
  intro x hx
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hx with ⟨hne, ⟨i, hi, hxi⟩ | ⟨i, hi, _⟩⟩
  · have hi0 : i = 0 := by simpa [onlyBond] using hi
    simpa [hi0, shift_zero_east] using hxi
  · have hx0 : x = 0 := ((by simpa [onlyBond] using hi : x = 0 ∧ i = 0)).1
    exact (hne hx0.symm).elim

-- Closed sites do not admit even a length-zero path.
example : siteCluster (fun _ ↦ false) 0 = ∅ := by
  ext x
  simp [siteCluster]

private def twoSites (x : Site 3) : Bool := decide (x = 0 ∨ x = east)

private lemma adj_zero_east : (hypercubicLattice 3).Adj 0 east := by
  rw [hypercubicLattice_adj]
  decide

-- The origin and its neighbor are connected when both are open.
example : east ∈ siteCluster twoSites 0 := by
  refine ⟨by simp [twoSites], SimpleGraph.Adj.reachable ?_⟩
  rw [siteGraph, SimpleGraph.map_adj]
  exact ⟨⟨0, by simp [twoSites]⟩, ⟨east, by simp [twoSites]⟩, adj_zero_east, rfl, rfl⟩

-- Opening just one endpoint does not open the edge; the open origin still belongs to its cluster.
example : siteCluster (fun x ↦ decide (x = (0 : Site 3))) 0 = {(0 : Site 3)} := by
  have h : siteGraph (fun x ↦ decide (x = (0 : Site 3))) = ⊥ := by
    ext x y
    rw [siteGraph, SimpleGraph.map_adj, SimpleGraph.bot_adj]
    refine ⟨?_, False.elim⟩
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, _, _⟩
    have ha0 : a = 0 := of_decide_eq_true ha
    have hb0 : b = 0 := of_decide_eq_true hb
    exact ((SimpleGraph.induce_adj.1 hab).ne (ha0.trans hb0.symm))
  ext y
  simp [siteCluster, h, eq_comm]

private lemma real_all_true {E : Type} [Countable E] (p : ℝ≥0) (hp : p ≤ 1) (F : Finset E) :
    (bernoulliProductMeasure p hp).real (cylinder F {fun _ ↦ true}) = (p : ℝ) ^ F.card := by
  rw [realProb_cylinder, bernoulliProductMeasure.real_singleton]
  simp [bernoulliMeasure_real_singleton]

-- The two models have the specified one-bit marginals and two-bit product probabilities.
example : (bondLaw (1 / 3)).real (cylinder {(0, 0)} {fun _ ↦ true}) = 1 / 3 := by
  rw [bondLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

example : (siteLaw (1 / 3)).real (cylinder {0} {fun _ ↦ true}) = 1 / 3 := by
  rw [siteLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

example : (bondLaw (1 / 3)).real (cylinder {(0, 0), (0, 1)} {fun _ ↦ true}) = 1 / 9 := by
  classical
  have h : ((0, 0) : Bond) ≠ (0, 1) := by simp
  rw [bondLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal', h]

example : (siteLaw (1 / 3)).real (cylinder {0, east} {fun _ ↦ true}) = 1 / 9 := by
  classical
  rw [siteLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal', east_ne_zero.symm]

-- Test the clamping of both laws on each side of the unit interval.
example : (bondLaw (-1)).real (cylinder {(0, 0)} {fun _ ↦ true}) = 0 := by
  rw [bondLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

example : (bondLaw 2).real (cylinder {(0, 0)} {fun _ ↦ true}) = 1 := by
  rw [bondLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

example : (siteLaw (-1)).real (cylinder {0} {fun _ ↦ true}) = 0 := by
  rw [siteLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

example : (siteLaw 2).real (cylinder {0} {fun _ ↦ true}) = 1 := by
  rw [siteLaw, real_all_true]
  norm_num [Set.coe_projIcc, Real.coe_toNNReal']

-- Pin down both separate events, the origin, strict positivity, and restriction to `[0, 1]`.
example : bondCritical = sInf (Set.Icc 0 1 ∩
    {p : ℝ | 0 < bondLaw p {ω | (bondCluster ω (0 : Site 3)).Infinite}}) := rfl

example : siteCritical = sInf (Set.Icc 0 1 ∩
    {p : ℝ | 0 < siteLaw p {ω | (siteCluster ω (0 : Site 3)).Infinite}}) := rfl

-- A client can use the two thresholds as parameters of the corresponding laws without a coupling.
example : IsProbabilityMeasure (bondLaw bondCritical) ∧
    IsProbabilityMeasure (siteLaw siteCritical) := by
  refine ⟨?_, ?_⟩
  · unfold bondLaw
    dsimp only
    infer_instance
  · unfold siteLaw
    dsimp only
    infer_instance

end MathlibExtTest.Probability.Percolation.CubicLaws
