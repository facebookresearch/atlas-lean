/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ElsnerSpectralVariation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.ElsnerSpectralVariation

-- In dimension one the bound is Lipschitz, even when one or both matrices vanish.
example (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖ := by
  simpa using A.elsner_spectral_variation B

private abbrev block (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; t, 0]

private lemma spectrum_block (w : ℂ) : spectrum ℂ (block (w ^ 2)) = {w, -w} := by
  ext z
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two]
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  have he : z ^ 2 - (block (w ^ 2)).trace * z + (block (w ^ 2)).det = (z - w) * (z + w) := by
    simp [block, trace, Fin.sum_univ_two, det_fin_two]; ring
  rw [he, mul_eq_zero]; simp [sub_eq_zero, eq_neg_iff_add_eq_zero]

-- Perturb the lower-left entry of a defective Jordan block by w². Its eigenvalues move from
-- zero to ±w, so the Hausdorff displacement is exactly ‖w‖, not of order ‖w‖².
example (w : ℂ) :
    Metric.hausdorffDist (spectrum ℂ (block (w ^ 2))) (spectrum ℂ (block 0)) = ‖w‖ ∧
      ‖w‖ ^ 2 ≤ (‖block (w ^ 2)‖ + ‖block 0‖) * ‖block (w ^ 2) - block 0‖ := by
  have hzero : spectrum ℂ (block 0) = {0} := by simpa using spectrum_block 0
  have hd : Metric.hausdorffDist (spectrum ℂ (block (w ^ 2))) (spectrum ℂ (block 0)) = ‖w‖ := by
    rw [hzero, spectrum_block]
    apply le_antisymm
    · apply Metric.hausdorffDist_le_of_mem_dist (norm_nonneg _)
      · rintro _ (rfl | rfl) <;> exact ⟨0, by simp, by simp⟩
      · rintro _ rfl; exact ⟨w, by simp, by simp⟩
    · have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (Set.insert_nonempty w {-w}) (Set.singleton_nonempty (0 : ℂ))
          ((Set.finite_singleton (-w)).insert w).isBounded (Set.finite_singleton (0 : ℂ)).isBounded
      have h := Metric.infDist_le_hausdorffDist_of_mem (Set.mem_insert w {-w}) hfin
      simpa using h
  refine ⟨hd, ?_⟩
  rw [← hd]
  simpa only [Fintype.card_fin, Nat.reduceSub, pow_one] using
    (block (w ^ 2)).elsner_spectral_variation (block 0)

end MathlibExtTest.Analysis.Matrix.ElsnerSpectralVariation
