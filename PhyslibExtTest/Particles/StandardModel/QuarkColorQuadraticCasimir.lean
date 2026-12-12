/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Particles.StandardModel.QuarkColorQuadraticCasimir

/-!
# Tests for the quadratic Casimir of the quark color representation

The concrete half-scaled Gell-Mann matrices satisfy both cases of trace normalization,
including the eighth generator. The exported Casimir theorem gives the diagonal matrix
with entries `4 / 3` and trace `4`.

Sources: Particle Data Group, *Quantum Chromodynamics* (2024), §9.1, pp. 1–2,
https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf; D. Tong, *The Standard Model*,
ch. 3, Eqs. (3.4)–(3.6), and §3.1.4, Eqs. (3.27) and (3.31),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf.
-/

namespace PhyslibExtTest.Particles.StandardModel.QuarkColorQuadraticCasimir

private noncomputable def generators (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) •
    (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1

private theorem normalization (a b : Fin 8) :
    Matrix.trace (generators a * generators b) = if a = b then (1 / 2 : ℂ) else 0 := by
  rw [generators, generators, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, ← SULieAlgebra.ofReal_adjointContr_tmul,
    SULieAlgebra.adjointContr_gellMannMatrices]
  by_cases h : a = b <;> simp [h, smul_eq_mul]

example : Matrix.trace (generators 7 * generators 7) = (1 / 2 : ℂ) := by
  simpa using normalization 7 7

example : Matrix.trace (generators 2 * generators 7) = 0 := by
  simpa using normalization 2 7

example : ∑ a : Fin 8, generators a * generators a =
    !![(4 / 3 : ℂ), 0, 0; 0, 4 / 3, 0; 0, 0, 4 / 3] := by
  rw [PhyslibExt.Particles.StandardModel.quarkColor_quadraticCasimir generators (fun _ => rfl)
    normalization]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply]

example : Matrix.trace (∑ a : Fin 8, generators a * generators a) = (4 : ℂ) := by
  rw [PhyslibExt.Particles.StandardModel.quarkColor_quadraticCasimir generators (fun _ => rfl)
    normalization, Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_succ]

end PhyslibExtTest.Particles.StandardModel.QuarkColorQuadraticCasimir
