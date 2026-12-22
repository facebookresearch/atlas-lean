/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FoldedSingularities
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for folded singularities of a three-variable action-potential model

At parameters with distinct time constants, nonzero slopes of both signs and distinct
reversal potentials, the tests instantiate `folded_singularities` and exercise the
fast-time scaling and singular limit, the graph chart, the reduced equations along a
linear chart curve with matching slow velocity, the desingularized field, and an
ordinary singularity realized by choosing `G_K` so that a concrete chart point has
vanishing current and slow rates. The folded-singularity, node, saddle, focus and
disjointness clauses are applied as implications.

Source: P. Kügler, A. H. Erhardt and M. A. K. Bulelzai, "Early afterdepolarizations in
cardiac action potentials as mixed mode oscillations due to a folded node singularity",
PLOS ONE 13(12) (2018), e0209498, https://doi.org/10.1371/journal.pone.0209498;
Eq. (1), steady-state functions, Eqs. (3)–(11), pp. 3–8.
-/

@[expose] public section

namespace DomainsTest.Biology.FoldedSingularities

open Topology
open WantedExt.Biology.FoldedSingularitiesWanted

private def P₀ : Parameters where
  Cm := 1
  τf := 1
  τx := 2
  GCa := 1
  GK := 1
  ECa := 0
  EK := -1
  VTd := 0
  VTf := 0
  VTx := 0
  kd := 1
  kf := 2
  kx := -1

private theorem hCm₀ : 0 < P₀.Cm := by simp [P₀]
private theorem hτf₀ : 0 < P₀.τf := by simp [P₀]
private theorem hτx₀ : 0 < P₀.τx := by simp [P₀]
private theorem hkd₀ : P₀.kd ≠ 0 := by simp [P₀]
private theorem hkf₀ : P₀.kf ≠ 0 := by simp [P₀]
private theorem hkx₀ : P₀.kx ≠ 0 := by simp [P₀]
private theorem hGCa₀ : 0 < P₀.GCa := by simp [P₀]

private theorem hne11 : ((![1, 1] : Chart)) 0 ≠ P₀.ECa := by simp [P₀]

private noncomputable def x₁ : ℝ := gate 0 (-1) 1

private noncomputable def P₁ : Parameters where
  Cm := 1
  τf := 1
  τx := 2
  GCa := 1
  GK := -(gate 0 2 1 * gate 0 1 1) / (x₁ * 2)
  ECa := 0
  EK := -1
  VTd := 0
  VTf := 0
  VTx := 0
  kd := 1
  kf := 2
  kx := -1

private noncomputable def q₁ : Chart := ![1, x₁]

private theorem hCm₁ : 0 < P₁.Cm := by simp [P₁]
private theorem hτf₁ : 0 < P₁.τf := by simp [P₁]
private theorem hτx₁ : 0 < P₁.τx := by simp [P₁]
private theorem hkd₁ : P₁.kd ≠ 0 := by simp [P₁]
private theorem hkf₁ : P₁.kf ≠ 0 := by simp [P₁]
private theorem hkx₁ : P₁.kx ≠ 0 := by simp [P₁]
private theorem hGCa₁ : 0 < P₁.GCa := by simp [P₁]

private theorem hne₁ : q₁ 0 ≠ P₁.ECa := by simp [q₁, P₁]

private theorem hx₁_ne : x₁ ≠ 0 := by
  simp only [x₁, gate]
  exact div_ne_zero one_ne_zero
    (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))

private theorem hd₁_ne : gate 0 1 1 ≠ 0 := by
  simp only [gate]
  exact div_ne_zero one_ne_zero
    (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))

private theorem hφ₁ : criticalGraph P₁ ![1, x₁] = gate 0 2 1 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hx2 : x₁ * 2 ≠ 0 := mul_ne_zero hx₁_ne h2
  have hgd : gate 0 1 1 * x₁ ≠ 0 := mul_ne_zero hd₁_ne hx₁_ne
  simp [criticalGraph, P₁]
  norm_num
  field_simp
  rw [div_eq_iff hgd]
  ring

private theorem hslowX₁ : slowX P₁ (graphPoint P₁ q₁) = 0 := by
  simp [slowX, graphPoint, q₁, P₁, x₁]

private theorem hslowF₁ : slowF P₁ (graphPoint P₁ q₁) = 0 := by
  have hφ₁' : criticalGraph P₁ q₁ = gate 0 2 1 := by simpa [q₁] using hφ₁
  simp only [slowF, graphPoint, hφ₁']
  simp [P₁, q₁]

private theorem hcur₁ : current P₁ (graphPoint P₁ q₁) = 0 := by
  have hne1 : (1 : ℝ) ≠ P₁.ECa := by simp [P₁]
  simpa [graphPoint, q₁] using
    ((folded_singularities P₁ hCm₁ hτf₁ hτx₁ hkd₁ hkf₁ hkx₁ hGCa₁).2.2.2.1 1 _ x₁ hne1).mpr rfl

private theorem hord₁ : IsOrdinary P₁ q₁ := ⟨hne₁, hcur₁, hslowF₁, hslowX₁⟩

example : P₀.Cm • fullField P₀ ![1, 2, 3] = fastField P₀ P₀.Cm ![1, 2, 3] :=
  (folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).1 _

example : Filter.Tendsto (fun ε : ℝ => fastField P₀ ε ![1, 2, 3]) (nhds 0)
    (nhds (layerField P₀ ![1, 2, 3])) :=
  (folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.1 _

example : current P₀ (graphPoint P₀ ![1, 1]) = 0 := by
  simpa [graphPoint] using ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.1 1 _ 1 hne11).mpr rfl

example : layerField P₀ (graphPoint P₀ ![1, 1]) = 0 := by
  have hcur : current P₀ (graphPoint P₀ ![1, 1]) = 0 := by
    simpa [graphPoint] using ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.1 1 _ 1 hne11).mpr rfl
  rw [((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.1 (graphPoint P₀ ![1, 1])).2]
  exact hcur

example : ![1, 2, 3] ∈ attractingPart P₀ ↔
    current P₀ ![1, 2, 3] = 0 ∧ hV P₀ ![1, 2, 3] < 0 :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.1 _).1

example : ![1, 2, 3] ∈ foldSet P₀ ↔ current P₀ ![1, 2, 3] = 0 ∧
    hV P₀ ![1, 2, 3] = 0 ∧ hVV P₀ ![1, 2, 3] ≠ 0 :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.1 _).2.2

example : ![1, 0] 1 = slowX P₀ (graphPoint P₀ ![1, x₁]) := by
  simp [slowX, graphPoint, P₀, x₁]

example : (HasDerivAt (fun u : ℝ => criticalGraph P₀ (![u, x₁] : Chart))
      (slowF P₀ (graphPoint P₀ ![1, x₁])) 1 ∧
      ![1, 0] 1 = slowX P₀ (graphPoint P₀ ![1, x₁])) ↔
    (-hV P₀ (graphPoint P₀ ![1, x₁]) * ![1, 0] 0 = numerator P₀ ![1, x₁] ∧
      ![1, 0] 1 = slowX P₀ (graphPoint P₀ ![1, x₁])) := by
  have hqv : HasDerivAt (fun u : ℝ => (![u, x₁] : Chart)) ![1, 0] 1 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h : HasDerivAt (fun u : ℝ => u) (1 : ℝ) 1 := hasDerivAt_id' 1
      simpa using h
    · have h : HasDerivAt (fun _ : ℝ => x₁) (0 : ℝ) 1 := hasDerivAt_const 1 x₁
      simpa using h
  have hne : ((fun u : ℝ => (![u, x₁] : Chart)) 1) 0 ≠ P₀.ECa := by simp [P₀]
  exact (folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.1 (fun u : ℝ => (![u, x₁] : Chart)) ![1, 0] 1 hne hqv

example : DifferentiableAt ℝ (desingularizedField P₀) ![1, 1] :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.1 ![1, 1] hne11).1

example (h : IsOrdinary P₀ ![1, 1]) : fullField P₀ (graphPoint P₀ ![1, 1]) = 0 :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.1 ![1, 1] hne11).2.1.mp h

example : fullField P₁ (graphPoint P₁ q₁) = 0 :=
  ((folded_singularities P₁ hCm₁ hτf₁ hτx₁ hkd₁ hkf₁ hkx₁ hGCa₁).2.2.2.2.2.2.2.1 q₁ hne₁).2.1.mp hord₁

example : desingularizedField P₁ q₁ = 0 :=
  ((folded_singularities P₁ hCm₁ hτf₁ hτx₁ hkd₁ hkf₁ hkx₁ hGCa₁).2.2.2.2.2.2.2.1 q₁ hne₁).2.2.1 hord₁

example (h : IsFolded P₀ ![1, 1]) : desingularizedField P₀ ![1, 1] = 0 :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.1 ![1, 1] hne11).2.2.2.2 h

example (h : IsFoldedNode P₀ ![1, 1]) :
    ∃ l₁ l₂ : ℝ, IsEigenvaluePair (chartJacobian P₀ ![1, 1]) l₁ l₂ ∧ 0 < l₁ * l₂ :=
  (((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).1.mp h).2

example (h : IsFoldedSaddle P₀ ![1, 1]) :
    ∃ l₁ l₂ : ℝ, IsEigenvaluePair (chartJacobian P₀ ![1, 1]) l₁ l₂ ∧ l₁ * l₂ < 0 :=
  (((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).2.1.mp h).2

example (h : IsFoldedFocus P₀ ![1, 1]) :
    ∃ z : ℂ, IsEigenvaluePair (chartJacobian P₀ ![1, 1]) z (star z) ∧ z.im ≠ 0 :=
  (((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).2.2.1.mp h).2

example : ¬ (IsFoldedNode P₀ ![1, 1] ∧ IsFoldedSaddle P₀ ![1, 1]) :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).2.2.2.1

example : ¬ (IsFoldedNode P₀ ![1, 1] ∧ IsFoldedFocus P₀ ![1, 1]) :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).2.2.2.2.1

example : ¬ (IsFoldedSaddle P₀ ![1, 1] ∧ IsFoldedFocus P₀ ![1, 1]) :=
  ((folded_singularities P₀ hCm₀ hτf₀ hτx₀ hkd₀ hkf₀ hkx₀ hGCa₀).2.2.2.2.2.2.2.2 ![1, 1]).2.2.2.2.2

end DomainsTest.Biology.FoldedSingularities
