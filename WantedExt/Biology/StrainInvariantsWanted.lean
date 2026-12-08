/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace WantedExt.Biology.StrainInvariantsWanted

open Matrix

/-- **Strain invariants of a fibre-reinforced solid and their isochoric counterparts.**
Let `F` be a real `3 × 3` deformation gradient in orthonormal coordinates with
`J = det F > 0`, let `M` be a unit reference fibre direction, and let `a₀ 0`, `a₀ 1` be the
reference mean directions of two fibre families. Write `X : Y = trace (X * Yᵀ)` and use real
powers. Then there are `C = Fᵀ F`, `B = F Fᵀ`, `I₁ = trace C`, `I₂ = (I₁² - trace C²) / 2`,
`I₄ = M · C M`, `I₅ = M · C² M` and `I₄ᵢ = C : (a₀ i ⊗ a₀ i)`. Moreover `F̄ = J^(-1/3) F`
has `det F̄ = 1`, and `C̄ = F̄ᵀ F̄ = J^(-2/3) C`, `Ī₁ = trace C̄ = J^(-2/3) I₁` and
`Ī₄ᵢ = C̄ : (a₀ i ⊗ a₀ i) = J^(-2/3) I₄ᵢ`. The dimension three is what the powers `-1/3` and
`-2/3` require.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft
fibrous solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
pp. 561–563, the unit vector M after (3), equations (9), (10), (21), and the text
following (22),
https://doi.org/10.1016/j.euromechsol.2014.09.005. -/
public theorem_wanted strain_invariants
    (F : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ)
    (a₀ : Fin 2 → Fin 3 → ℝ) (hJ : 0 < F.det) (hM : dotProduct M M = 1) :
    let J := F.det
    ∃ (C B Fbar Cbar : Matrix (Fin 3) (Fin 3) ℝ)
      (I₁ I₂ I₄ I₅ Ibar₁ : ℝ) (I₄family Ibar₄family : Fin 2 → ℝ),
      C = Fᵀ * F ∧
      B = F * Fᵀ ∧
      I₁ = trace C ∧
      I₂ = (I₁ ^ 2 - trace (C ^ 2)) / 2 ∧
      I₄ = dotProduct M (C.mulVec M) ∧
      I₅ = dotProduct M ((C ^ 2).mulVec M) ∧
      (∀ i : Fin 2, I₄family i = trace (C * (vecMulVec (a₀ i) (a₀ i))ᵀ)) ∧
      Fbar = Real.rpow J (-(1 / 3 : ℝ)) • F ∧
      Fbar.det = 1 ∧
      Cbar = Fbarᵀ * Fbar ∧
      Cbar = Real.rpow J (-(2 / 3 : ℝ)) • C ∧
      Ibar₁ = trace Cbar ∧
      Ibar₁ = Real.rpow J (-(2 / 3 : ℝ)) * I₁ ∧
      (∀ i : Fin 2,
        Ibar₄family i = trace (Cbar * (vecMulVec (a₀ i) (a₀ i))ᵀ)) ∧
      (∀ i : Fin 2, Ibar₄family i = Real.rpow J (-(2 / 3 : ℝ)) * I₄family i)

end WantedExt.Biology.StrainInvariantsWanted
