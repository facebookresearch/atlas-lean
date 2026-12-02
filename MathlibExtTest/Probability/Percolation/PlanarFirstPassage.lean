/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.PlanarFirstPassage
import Mathlib.Tactic.NormNum

/-! Concrete checks for walking costs, passage time, coordinate rounding and the limit shape. -/

open ProbabilityTheory.PlanarFirstPassage
open scoped Sym2

private def east : Vertex := fun i => if i = 0 then 1 else 0

private theorem adj_east : (StatMech.Lattice.hypercubicLattice 2).Adj 0 east := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
  norm_num [east]

/-- Going east and returning across the same unoriented edge pays its weight twice. -/
example : walkCost (fun _ => 3)
    (.cons adj_east (.cons adj_east.symm SimpleGraph.Walk.nil)) = 6 := by
  rw [walkCost_cons, walkCost_cons, walkCost_nil]
  norm_num

private theorem cost_three_le_of_ne {x y : Vertex} (p : Walk x y) (hxy : x ≠ y) :
    3 ≤ walkCost (fun _ => 3) p := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons e q =>
    rw [walkCost_cons]
    exact le_add_of_nonneg_right (walkCost_nonneg _ (fun _ => by norm_num) q)

/-- With constant cost three, the time to an adjacent site is exactly three. -/
example : passageTime (fun _ => 3) 0 east = 3 := by
  apply le_antisymm
  · have h := passageTime_le_walkCost (fun _ => 3) (fun _ => by norm_num)
      (.cons adj_east SimpleGraph.Walk.nil)
    simpa [walkCost_cons] using h
  · refine le_passageTime _ _ _ (fun p => cost_three_le_of_ne p ?_)
    intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num [east] at h0

/-- In particular, the diagonal is zero even when every edge has positive cost. -/
example : passageTime (fun _ => 3) east east = 0 :=
  passageTime_self _ (fun _ => by norm_num) _

/-- Floor rounding of a negative fractional coordinate rounds away from zero. -/
example : latticeFloor (WithLp.toLp 2 (fun _ : Fin 2 => (-1 / 2 : ℝ))) 0 = -1 := by
  rw [latticeFloor_apply, Int.floor_eq_iff]
  norm_num

/-- The origin belongs to the limit shape of any time constant. -/
example (μ : Seminorm ℝ Plane) : 0 ∈ limitShape μ := by
  simp

private theorem zero_walkCost {x y : Vertex} (p : Walk x y) : walkCost (fun _ => 0) p = 0 := by
  induction p with
  | nil => exact walkCost_nil _ _
  | cons h q ih => rw [walkCost_cons, ih, zero_add]

private theorem zero_passageTime (x y : Vertex) : passageTime (fun _ => 0) x y = 0 := by
  obtain ⟨p⟩ := StatMech.Lattice.hypercubicLattice_two_reachable x y
  apply le_antisymm
  · simpa only [zero_walkCost] using passageTime_le_walkCost (fun _ => 0) (fun _ => le_rfl) p
  · exact passageTime_nonneg _ (fun _ => le_rfl) _ _

/-- Zero edge weights cannot give a positive time constant in a nonzero direction. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (μ : Seminorm ℝ Plane) :
    ¬ IsTimeConstant P (fun _ _ => 0) μ := by
  intro h
  obtain ⟨hpos, hlim⟩ := (isTimeConstant_iff _ _ _).mp h
  let v : Plane := WithLp.toLp 2 fun _ : Fin 2 => (1 : ℝ)
  have hv : v ≠ 0 := by
    intro hz
    have h0 := congrArg (fun x : Plane => x (0 : Fin 2)) hz
    norm_num [v] at h0
  obtain ⟨ω, hω⟩ := (hlim v).exists
  have hzero : μ v = 0 := by
    apply tendsto_nhds_unique (f := fun _ : ℝ => (0 : ℝ)) (l := Filter.atTop)
    · simpa only [zero_passageTime, zero_div] using hω
    · exact tendsto_const_nhds
  exact (ne_of_gt (hpos v hv)) hzero

/-- The rate-one exponential law is the shape-one, rate-one Gamma law on every edge. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (τ : Edge → Ω → ℝ) :
    ExponentialEnvironment P τ ↔ GammaEnvironment 1 1 P τ := by
  rfl

/-- The Gamma(1,1) environment supplies independent weights with exponential marginals. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {τ : Edge → Ω → ℝ}
    (h : GammaEnvironment 1 1 P τ) (e : Edge) :
    ProbabilityTheory.iIndepFun τ P ∧
      MeasureTheory.Measure.map (τ e) P = ProbabilityTheory.expMeasure 1 :=
  ⟨h.independent, h.marginal e⟩
