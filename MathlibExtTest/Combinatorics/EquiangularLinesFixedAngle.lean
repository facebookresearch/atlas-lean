/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EquiangularLinesFixedAngle
import MathlibExt.Combinatorics.EquiangularLines.Gram
import MathlibExt.Combinatorics.EquiangularLines.GraphSpectrum
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for equiangular lines with a fixed angle
-/

namespace MathlibExtTest.Combinatorics.EquiangularLinesFixedAngle

open Filter Matrix Topology
open MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle

/-- The empty set is an equiangular system for every angle and dimension. -/
private def emptySystem (α : ℝ) (d : ℕ) : EquiangularLines α d :=
  ⟨∅, by simp, by simp⟩

example (α : ℝ) (d : ℕ) : (emptySystem α d).carrier.ncard = 0 := by
  simp [emptySystem]

-- If the spectral radius order is infinite, then `N α d / d → 1`.
example (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hk : spectralRadiusOrder ((1 - α) / (2 * α)) = ⊤) :
    Tendsto (fun d : ℕ => (N α d : ℝ) / d) atTop (𝓝 1) := by
  obtain ⟨e, he, hN⟩ := (theorem_1_2 α hα).2 hk
  have he0 : Tendsto (fun d : ℕ => e d / d) atTop (𝓝 0) := he.tendsto_div_nhds_zero
  have h1 : Tendsto (fun d : ℕ => 1 + e d / d) atTop (𝓝 1) := by
    simpa using he0.const_add 1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [hN d]
  field_simp

/-! ### The spectral API on small graphs -/

open MathlibExt.Combinatorics.EquiangularLines

-- The empty graph has top eigenvalue `0`.
example (n : ℕ) : topEig (⊥ : SimpleGraph (Fin n)) Set.univ = 0 := by
  refine le_antisymm ?_ (topEig_nonneg _ _)
  apply Real.sSup_nonpos
  rintro _ ⟨x, -, rfl⟩
  simp [adjQuad]

/-- The adjacency form of the complete graph on two vertices. -/
private lemma adjQuad_top_two (x : Fin 2 → ℝ) :
    adjQuad (⊤ : SimpleGraph (Fin 2)) x = 2 * x 0 * x 1 := by
  simp [adjQuad, dotProduct, mulVec, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
  ring

/-- The complete graph on two vertices has top eigenvalue `1`: the upper bound is
`2 x₀ x₁ ≤ x₀² + x₁²`, and the Rayleigh bound at `(1, 1)` gives the lower bound. -/
private lemma topEig_top_two : topEig (⊤ : SimpleGraph (Fin 2)) Set.univ = 1 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    have hx' : x 0 * x 0 + x 1 * x 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hx
    rw [adjQuad_top_two]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · have h := adjQuad_le_topEig (⊤ : SimpleGraph (Fin 2)) (S := Set.univ) (x := fun _ => 1)
      fun v hv => absurd (Set.mem_univ v) hv
    rw [adjQuad_top_two] at h
    simp only [dotProduct, Fin.sum_univ_two] at h
    linarith

/-- The adjacency matrix of the complete graph on two vertices has spectral radius `1`. -/
private lemma spectralRadius_top_two :
    spectralRadius ℝ ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) = ENNReal.ofReal 1 := by
  rw [spectralRadius_adjMatrix, topEig_top_two]

-- Hence some graph on two vertices has spectral radius `1`, so `k(1) ≤ 2`.
example : spectralRadiusOrder 1 ≤ 2 := by
  unfold spectralRadiusOrder
  refine iInf₂_le 2 ⟨⊤, ?_⟩
  convert spectralRadius_top_two using 3

-- The all-ones matrix is positive semidefinite.
example : (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef :=
  posSemidef_allOnes

-- Restricting a supported vector and extending it by zero gives the vector back.
example (x : Fin 3 → ℝ) (hx : SupportedOn {0, 1} x) :
    Function.extend Subtype.val (fun t : ({0, 1} : Set (Fin 3)) => x t) 0 = x :=
  extend_val_restrict hx

end MathlibExtTest.Combinatorics.EquiangularLinesFixedAngle
