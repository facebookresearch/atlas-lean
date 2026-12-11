/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.LinearProgramming.FreeVariables

/-! Feasible polyhedra on small instances. The program `maximise x subject to x ≤ 1, x ≥ 0` has
the bounded segment `[0, 1]` as feasible region, which is compact and has an optimal vertex by
`simplex_algorithm`; the program with no constraints besides `x ≥ 0` has the ray `[0, ∞)`, which
is not compact. The orthant and stacked descriptions are instantiated, with a free point that
the nonnegativity constraint excludes. The free program `maximise x subject to x ≤ 1` is solved
through its split program, with feasibility stated; an infeasible split point whose image is the
free optimum shows that the comparison-only `IsMaxOn` predicate does not imply feasibility. -/

@[expose] public section

open Set Matrix MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

namespace MathlibExtTest.Geometry.LinearProgramming.FreeVariables

/-- `maximise x subject to x ≤ 1 and x ≥ 0`. -/
def segmentLP : LinearProgram 1 1 where
  c := ![1]
  b := ![1]
  A := !![1]

theorem mem_feasible_segmentLP {x : Fin 1 → ℝ} : x ∈ segmentLP.feasible ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [LinearProgram.mem_feasible_iff, segmentLP, Pi.le_def, Fin.forall_fin_one,
    Pi.zero_apply]
  simp [Matrix.mulVec, dotProduct, and_comm]

/-- Warm-up: the segment program has a compact feasible region. -/
theorem isCompact_feasible_segmentLP : IsCompact segmentLP.feasible := by
  refine segmentLP.isCompact_feasible
    ((isCompact_Icc (a := (0 : Fin 1 → ℝ)) (b := 1)).isBounded.subset fun x hx => ?_)
  rw [mem_feasible_segmentLP] at hx
  exact ⟨fun i => by fin_cases i; exact hx.1, fun i => by fin_cases i; exact hx.2⟩

/-- The segment program has an optimal solution that is a vertex of its feasible region. -/
theorem exists_optimal_vertex_segmentLP :
    ∃ x ∈ segmentLP.feasible, IsMaxOn segmentLP.objective segmentLP.feasible x ∧
      x ∈ segmentLP.feasible.extremePoints ℝ :=
  simplex_algorithm segmentLP ⟨0, mem_feasible_segmentLP.2 (by norm_num)⟩
    isCompact_feasible_segmentLP.isBounded

/-- The stacked description `[A; -I] x ≤ [b; 0]` of the segment program. -/
theorem feasible_segmentLP_eq_stacked :
    segmentLP.feasible =
      {x | Matrix.fromRows !![(1 : ℝ)] (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x ≤
        Sum.elim ![1] 0} :=
  segmentLP.feasible_eq_stacked

/-- The free point `x = -1` satisfies `x ≤ 1` but not the nonnegativity constraint, so the
orthant intersection removes it. -/
theorem neg_one_free_not_feasible :
    (![-1] : Fin 1 → ℝ) ∈ {x | segmentLP.A *ᵥ x ≤ segmentLP.b} ∧
      (![-1] : Fin 1 → ℝ) ∉ segmentLP.feasible := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i
    simp [segmentLP, Matrix.mulVec, dotProduct]
  · have := (mem_feasible_segmentLP.1 h).1
    norm_num at this

/-- `maximise x subject to x ≥ 0` (no other constraint). -/
def rayLP : LinearProgram 1 0 where
  c := ![1]
  b := ![]
  A := 0

theorem mem_feasible_rayLP {x : Fin 1 → ℝ} : x ∈ rayLP.feasible ↔ 0 ≤ x 0 := by
  simp only [LinearProgram.mem_feasible_iff]
  constructor
  · exact fun h => h.2 0
  · intro h
    exact ⟨fun i => i.elim0, fun i => by fin_cases i; exact h⟩

/-- Negative control: the ray `[0, ∞)` is not compact. On a compact feasible region the
continuous coordinate `x 0` would attain a maximum, but `x 0 + 1` is again feasible. -/
theorem not_isCompact_feasible_rayLP : ¬ IsCompact rayLP.feasible := by
  intro h
  obtain ⟨z, hz, hmax⟩ := h.exists_isMaxOn ⟨0, mem_feasible_rayLP.2 le_rfl⟩
    (continuous_apply (0 : Fin 1)).continuousOn
  have hz' : (fun _ => z 0 + 1 : Fin 1 → ℝ) ∈ rayLP.feasible :=
    mem_feasible_rayLP.2 (by linarith [mem_feasible_rayLP.1 hz])
  have := hmax hz'
  simp only [mem_ofPred_eq] at this
  linarith

/-- The split program of `maximise x subject to x ≤ 1`, with variables `(u, v)` and `x = u - v`. -/
abbrev splitLP : LinearProgram (1 + 1) 1 := LinearProgram.splitFree ![1] !![(1 : ℝ)] ![1]

/-- `x = 1` maximises `x` over the free polyhedron `{x | x ≤ 1}`. -/
theorem free_isMaxOn_one :
    IsMaxOn (fun x => ![(1 : ℝ)] ⬝ᵥ x) {x | !![(1 : ℝ)] *ᵥ x ≤ ![1]} ![1] := by
  intro y hy
  have hy0 : y 0 ≤ 1 := by simpa [Matrix.mulVec, dotProduct] using hy 0
  show ![(1 : ℝ)] ⬝ᵥ y ≤ ![(1 : ℝ)] ⬝ᵥ ![1]
  simpa [dotProduct] using hy0

/-- Transfer: the free point `x = -5` of `{x | x ≤ 1}` is the image of the feasible point
`(u, v) = (0, 5)` of the split program. -/
theorem split_point :
    Fin.append ![0] ![5] ∈ splitLP.feasible ∧
      LinearProgram.splitVar (Fin.append ![0] ![5] : Fin (1 + 1) → ℝ) = ![-5] := by
  have hv : LinearProgram.splitVar (Fin.append ![0] ![5] : Fin (1 + 1) → ℝ) = ![-5] := by
    rw [LinearProgram.splitVar_append]
    ext i
    fin_cases i
    norm_num
  refine ⟨LinearProgram.mem_feasible_splitFree_iff.2 ⟨?_, ?_⟩, hv⟩
  · rw [hv]
    intro i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct]
  · exact LinearProgram.append_nonneg (fun i => by fin_cases i; simp)
      (fun i => by fin_cases i; norm_num)

/-- Transfer: the split point `(u, v) = (1, 0)` is a feasible optimal solution of the split
program, because its image `x = 1` is a feasible optimal solution of the free program. -/
theorem split_optimal :
    Fin.append ![1] ![0] ∈ splitLP.feasible ∧
      IsMaxOn splitLP.objective splitLP.feasible (Fin.append ![1] ![0]) := by
  have hv : LinearProgram.splitVar (Fin.append ![1] ![0] : Fin (1 + 1) → ℝ) = ![1] := by
    rw [LinearProgram.splitVar_append]
    ext i
    fin_cases i
    norm_num
  rw [LinearProgram.isOptimal_splitFree_iff _ _ _
    (LinearProgram.append_nonneg (fun i => by fin_cases i; norm_num)
      (fun i => by fin_cases i; simp)), hv]
  refine ⟨fun i => ?_, free_isMaxOn_one⟩
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct]

/-- Transfer: the positive and negative parts of the free optimum `x = 1` are a feasible optimal
solution of the split program. -/
theorem posNegSplit_optimal :
    LinearProgram.posNegSplit ![(1 : ℝ)] ∈ splitLP.feasible ∧
      IsMaxOn splitLP.objective splitLP.feasible (LinearProgram.posNegSplit ![(1 : ℝ)]) :=
  LinearProgram.isOptimal_posNegSplit _ _ _
    (fun i => by fin_cases i; norm_num [Matrix.mulVec, dotProduct]) free_isMaxOn_one

/-- Negative control: `(u, v) = (-1, -2)` maps to the free optimum `x = 1` and satisfies the
comparison-only `IsMaxOn` predicate of the split program, but it is not feasible, so it is not
an optimal solution. -/
theorem infeasible_split_with_optimal_image :
    LinearProgram.splitVar (Fin.append ![-1] ![-2] : Fin (1 + 1) → ℝ) = ![1] ∧
      IsMaxOn splitLP.objective splitLP.feasible (Fin.append ![-1] ![-2]) ∧
      Fin.append ![-1] ![-2] ∉ splitLP.feasible := by
  have hv : LinearProgram.splitVar (Fin.append ![-1] ![-2] : Fin (1 + 1) → ℝ) = ![1] := by
    rw [LinearProgram.splitVar_append]
    ext i
    fin_cases i
    norm_num
  refine ⟨hv, ?_, fun h => ?_⟩
  · rw [LinearProgram.isMaxOn_splitFree_iff, hv]
    exact free_isMaxOn_one
  · have := (LinearProgram.mem_feasible_splitFree_iff.1 h).2 (Fin.castAdd 1 0)
    rw [Pi.zero_apply, Fin.append_left] at this
    norm_num at this

end MathlibExtTest.Geometry.LinearProgramming.FreeVariables
