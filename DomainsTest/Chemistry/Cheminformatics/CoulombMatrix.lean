/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.CoulombMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coulomb matrices of two nuclei three atomic units apart

The points are `(0,0,0)` and `(3,0,0)` in Euclidean three-space. For the physical examples,
`∀ i, 0 < Z i` and `Function.Injective R`: H₂ has diagonal `1/2` and off-diagonal `1/3`;
with hydrogen and helium nuclei, the second diagonal becomes `2^(12/5)/2` and the repulsion
becomes `2/3`. The tests check symmetry, positivity, recovery of separation, translation,
negation, and the effect of swapping the two different charges. Outside the physical domain,
coincident nuclei have zero off-diagonal entry, and padding with a zero charge adds zero entries.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.CoulombMatrix

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def sites (i : Fin 2) : Space :=
  EuclideanSpace.single 0 (if i = 0 then 0 else 3)

private def charges (i : Fin 2) : ℝ := if i = 0 then 1 else 2

private theorem separation : dist (sites 0) (sites 1) = 3 := by
  change dist (PiLp.single 2 0 (0 : ℝ) : Space) (PiLp.single 2 0 3) = 3
  rw [PiLp.dist_single_same, Real.dist_eq]
  norm_num

private theorem sites_injective : Function.Injective sites := by
  have hne : sites 0 ≠ sites 1 := by
    intro heq
    have h := separation
    rw [heq, dist_self] at h
    norm_num at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim

private theorem charges_pos (i : Fin 2) : 0 < charges i := by
  fin_cases i <;> norm_num [charges]

private theorem hydrogenEntries : coulombMatrix (fun _ : Fin 2 ↦ 1) sites 0 0 = 1 / 2 ∧
    coulombMatrix (fun _ : Fin 2 ↦ 1) sites 1 1 = 1 / 2 ∧
    coulombMatrix (fun _ : Fin 2 ↦ 1) sites 0 1 = 1 / 3 := by
  simp [coulombMatrix_offDiag _ _ (by decide : (0 : Fin 2) ≠ 1), separation]

private theorem heteronuclearEntries : coulombMatrix charges sites 0 0 = 1 / 2 ∧
    coulombMatrix charges sites 1 1 = (1 / 2 : ℝ) * (2 : ℝ) ^ (12 / 5 : ℝ) ∧
    coulombMatrix charges sites 0 1 = 2 / 3 ∧ coulombMatrix charges sites 1 0 = 2 / 3 := by
  rw [(coulombMatrix_isSymm charges sites).apply 0 1]
  norm_num [coulombMatrix_offDiag _ _ (by decide : (0 : Fin 2) ≠ 1), charges, separation]

private theorem diatomic_symmetric : (coulombMatrix charges sites).IsSymm :=
  coulombMatrix_isSymm _ _

private theorem diatomic_pos (i j : Fin 2) : 0 < coulombMatrix charges sites i j :=
  coulombMatrix_pos charges sites charges_pos sites_injective i j

private theorem recoveredSeparation : charges 0 * charges 1 / coulombMatrix charges sites 0 1 = 3 :=
  (dist_eq_div_coulombMatrix charges sites (by decide : (0 : Fin 2) ≠ 1)
    (charges_pos 0).ne' (charges_pos 1).ne').symm.trans separation

private theorem diatomic_translate (v : Space) :
    coulombMatrix charges (fun i ↦ sites i + v) = coulombMatrix charges sites :=
  coulombMatrix_translate charges sites v

private theorem diatomic_neg : coulombMatrix charges (fun i ↦ -sites i) =
    coulombMatrix charges sites := coulombMatrix_isometry charges sites isometry_neg

private theorem diatomic_relabel (σ : Equiv.Perm (Fin 2)) :
    coulombMatrix (charges ∘ σ) (sites ∘ σ) = (coulombMatrix charges sites).submatrix σ σ :=
  coulombMatrix_relabel charges sites σ

private theorem swappedDiagonal : let σ := Equiv.swap (0 : Fin 2) 1
    coulombMatrix (charges ∘ σ) (sites ∘ σ) 0 0 = (1 / 2 : ℝ) * (2 : ℝ) ^ (12 / 5 : ℝ) := by
  simp [charges]

private theorem collision : coulombMatrix charges (fun _ ↦ sites 0) 0 1 = 0 := by
  simp [coulombMatrix_offDiag _ _ (by decide : (0 : Fin 2) ≠ 1)]

private theorem paddedDiatomic : coulombMatrix (Sum.elim charges (fun _ : Unit ↦ 0))
    (Sum.elim sites (fun _ ↦ sites 0)) = Matrix.fromBlocks (coulombMatrix charges sites) 0 0 0 :=
  coulombMatrix_zeroPad _ _ _

end Domains.Chemistry.Cheminformatics.CoulombMatrix
