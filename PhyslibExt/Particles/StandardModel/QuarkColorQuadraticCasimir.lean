/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases

/-!
# Quadratic Casimir of the quark color representation

The half-scaled Gell-Mann generators of `SU(3)` on `ℂ³` have quadratic Casimir `(4 / 3) • I₃`.

## i. Overview

The generators of the fundamental (quark color) representation are `T a = λᵃ / 2`, with
`λᵃ` Physlib's standard Gell-Mann matrices `SULieAlgebra.gellMannMatrices`, indexed by `Fin 8`
through `SULieAlgebra.GellMannIndex.equivThree`. With the trace normalization
`Matrix.trace (T a * T b) = δₐᵦ / 2`, the sum `∑ a, T a * T a` is `(4 / 3) • I₃`. The proof
evaluates the matrix sum entrywise, using the normalization of the eighth generator.

## ii. Key results

- `quarkColor_quadraticCasimir`: the quadratic Casimir of the fundamental representation.

## iii. Table of contents

- A. The quadratic Casimir

## iv. References

- Particle Data Group, *Quantum Chromodynamics* (2024), §9.1, pp. 1–2,
  https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf.
- D. Tong, *The Standard Model*, ch. 3, Eqs. (3.4)–(3.6), and §3.1.4, Eqs. (3.27) and (3.31),
  https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf.

-/

namespace PhyslibExt.Particles.StandardModel

/-! ## A. The quadratic Casimir -/

/-- Let `T a = λᵃ / 2` be the generators of the fundamental representation of `SU(3)` on `ℂ³`,
where `λᵃ` are the eight standard Gell-Mann matrices, indexed by `Fin 8` in the order
`λ₁, …, λ₈` using `SULieAlgebra.GellMannIndex.equivThree`. With the normalization
`Matrix.trace (T a * T b) = δₐᵦ / 2`, their quadratic Casimir is
`∑ a, T a * T a = (4 / 3) • I₃`. Products are products of the underlying complex matrices.

Sources: Particle Data Group, *Quantum Chromodynamics* (2024), §9.1, pp. 1–2,
https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf; D. Tong, *The Standard Model*,
ch. 3, Eqs. (3.4)–(3.6), and §3.1.4, Eqs. (3.27) and (3.31),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf. -/
public theorem quarkColor_quadraticCasimir
    (T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ)
    (hGenerators : ∀ a : Fin 8, T a = (1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)
    (hNormalization : ∀ a b : Fin 8,
      Matrix.trace (T a * T b) = if a = b then (1 / 2 : ℂ) else 0) :
    ∑ a : Fin 8, T a * T a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h8 := hNormalization 7 7
  simp only [hGenerators, congrFun SULieAlgebra.gellMannMatrices_three] at h8 ⊢
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ] at h8
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ]
  all_goals first | linear_combination h8 / 6 | linear_combination 2 * h8 / 3

end PhyslibExt.Particles.StandardModel
