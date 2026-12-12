/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TreePathProducts
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.TreeProduct Matrix Finset
private abbrev G := pathGraph 4
private lemma tree : G.IsTree := isTree_pathGraph_add_one 3
private def w : Fin 4 → Fin 4 → ℚ := !![0, 2, 0, 0; 3, 0, 1 / 2, 0; 0, 1, 0, -1; 0, 0, 2, 0]
private def p : G.Walk 0 3 := .cons (show G.Adj 0 1 by decide)
  (.cons (show G.Adj 1 2 by decide) (.cons (show G.Adj 2 3 by decide) .nil))
private lemma path : p.IsPath := by rw [Walk.isPath_def]; decide +kernel

-- Opposite directions have different products; the sparse inverse does too.
example : kernel tree w 0 3 = -1 ∧ kernel tree w 3 0 = 6 ∧ (kernel tree w).det = -15 / 2 := by
  rw [kernel_on_path tree w p path, kernel_on_path tree w p.reverse path.reverse, det_kernel]
  decide +kernel

example : (kernel tree w)⁻¹ 0 1 = 2 / 5 ∧ (kernel tree w)⁻¹ 1 0 = 3 / 5 ∧
    (kernel tree w)⁻¹ 1 1 = 4 / 5 ∧ (kernel tree w)⁻¹ 0 2 = 0 := by
  have good : ∀ e ∈ G.edgeFinset, defect w e ≠ 0 := by decide +kernel
  rw [(inverse_formula tree w).2 good]; decide +kernel

-- One nonzero orientation is sufficient. The other inverse entry can really vanish.
example : let u : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i < j then 3 else 0
    (kernel (isTree_pathGraph_add_one 1) u)⁻¹ 0 1 = -3 ∧
      (kernel (isTree_pathGraph_add_one 1) u)⁻¹ 1 0 = 0 := by
  intro u
  rw [(inverse_formula (isTree_pathGraph_add_one 1) u).2 (by decide +kernel)]
  decide +kernel

-- Two adjacent singular edges give two independent kernel dimensions.
private def singular (i j : Fin 4) : ℚ := if i = 3 ∨ j = 3 then 0 else 1
example : (kernel tree singular).rank = 2 ∧
    Module.finrank ℚ (kernel tree singular).mulVecLin.ker = 2 := by
  rw [rank_kernel, nullity_kernel]; decide +kernel

-- Over a ring with zero divisors, two nonzero defects can have zero product.
private def residue (i j : Fin 3) : ZMod 6 := if i < j then 1 else if j = 0 then 5 else 4
example : let H := pathGraph 3
    (∀ e ∈ H.edgeFinset, defect residue e ≠ 0) ∧
    (kernel (isTree_pathGraph_add_one 2) residue).det = 0 := by
  intro H; rw [det_kernel]; decide +kernel

-- A boundary label of -1 is allowed for positive semidefiniteness, but not definiteness.
private noncomputable def corr (i j : Fin 4) : ℝ := if i = 0 ∨ j = 0 then -1 else 1 / 2
example : (kernel tree corr).PosSemidef ∧ ¬(kernel tree corr).PosDef := by
  have sym (i j : Fin 4) (_ : G.Adj i j) : corr i j = corr j i := by simp [corr, or_comm]
  obtain ⟨psd, pd⟩ := positivity_criteria tree corr sym
  refine ⟨psd.mpr (fun i j _ => by unfold corr; split <;> norm_num), ?_⟩
  intro h; have bound := pd.mp h 0 1 (by decide); norm_num [corr] at bound

-- Empty product, not a zero-by-zero graph: a one-vertex tree has determinant one.
example : (Matrix.of fun i j : Fin 1 => (2 : ℤ) ^ (pathGraph 1).dist i j).det = 1 := by
  rw [uniform_det (isTree_pathGraph_add_one 0)]; norm_num
