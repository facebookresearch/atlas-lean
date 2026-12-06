/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.VectorColoring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for vector colorings

On the single-edge graph `⊤ : SimpleGraph (Fin 2)`, antipodal unit vectors are a strict and a
non-strict vector `2`-coloring, a non-strict but not a strict vector `3`-coloring, and their Gram
matrix is feasible for the vector-coloring program at `α = -1`.
-/

namespace MathlibExtTest.Combinatorics.SimpleGraph.VectorColoring

open _root_.SimpleGraph

/-- The first coordinate vector of the ambient space of `⊤ : SimpleGraph (Fin 2)`. -/
noncomputable def e : EuclideanSpace ℝ (Fin (Fintype.card (Fin 2))) :=
  EuclideanSpace.single ⟨0, by simp⟩ 1

/-- Antipodal unit vectors on the two vertices. -/
noncomputable def antipodal : Fin 2 → EuclideanSpace ℝ (Fin (Fintype.card (Fin 2))) :=
  fun v => if v = 0 then e else -e

theorem norm_antipodal (v : Fin 2) : ‖antipodal v‖ = 1 := by
  fin_cases v <;> simp [antipodal, e]

theorem inner_antipodal {i j : Fin 2} (h : i ≠ j) :
    inner ℝ (antipodal i) (antipodal j) = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all [antipodal, e]

example : (⊤ : SimpleGraph (Fin 2)).IsStrictVectorColoring 2 antipodal :=
  ⟨by norm_num, norm_antipodal, fun _ _ h => by rw [inner_antipodal h]; norm_num⟩

example : (⊤ : SimpleGraph (Fin 2)).IsVectorColoring 2 antipodal :=
  ⟨by norm_num, norm_antipodal, fun _ _ h => by rw [inner_antipodal h]; norm_num⟩

example : (⊤ : SimpleGraph (Fin 2)).IsVectorColoring 3 antipodal :=
  ⟨by norm_num, norm_antipodal, fun _ _ h => by rw [inner_antipodal h]; norm_num⟩

example : ¬ (⊤ : SimpleGraph (Fin 2)).IsStrictVectorColoring 3 antipodal := by
  rintro ⟨-, -, h⟩
  have := h 0 1 (by simp)
  rw [inner_antipodal (by decide)] at this
  norm_num at this

example : (⊤ : SimpleGraph (Fin 2)).VectorColoringSDPFeasible (-1)
    (Matrix.gram ℝ antipodal) :=
  ⟨(MathlibExt.Combinatorics.Optimization.GoemansWilliamson.sdpFeasible_gram
      (fun _ _ => 0) norm_antipodal).1,
    fun _ _ h => by rw [Matrix.gram_apply, inner_antipodal h]⟩

end MathlibExtTest.Combinatorics.SimpleGraph.VectorColoring
