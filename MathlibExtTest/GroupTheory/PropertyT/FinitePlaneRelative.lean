/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.FinitePlaneRelative
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations

@[expose] public section

/-!
# Tests for relative property (T) for the finite plane

The theorem applied in `SL₃(ZMod 3)` to the column subgroup `E_02(x) E_12(y)`, acted on by
`E_01(1)` and `E_10(1)`: a function almost invariant under these four transvections is almost
invariant under every `E_02(x)`.
-/

open Matrix Matrix.SpecialLinearGroup MathlibExt.GroupTheory.PropertyT

namespace MathlibExtTest.GroupTheory.PropertyT.FinitePlaneRelative

/-- Relative property (T) in `SL₃(ZMod 3)`: if `F` is moved by at most `ε ‖F‖` by each of `E_02(1)`,
`E_12(1)`, `E_01(1)` and `E_10(1)`, then it is moved by at most `√(116 ε) ‖F‖` by every
`E_02(x)`. -/
example (h01 : (0 : Fin 3) ≠ 1) (h02 : (0 : Fin 3) ≠ 2) (h12 : (1 : Fin 3) ≠ 2)
    (F : SpecialLinearGroup (Fin 3) (ZMod 3) → ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h₁ : ‖WithLp.toLp 2 (leftTranslate (transvection h02 (1 : ZMod 3)) F - F)‖ ≤
      ε * ‖WithLp.toLp 2 F‖)
    (h₂ : ‖WithLp.toLp 2 (leftTranslate (transvection h12 (1 : ZMod 3)) F - F)‖ ≤
      ε * ‖WithLp.toLp 2 F‖)
    (h₃ : ‖WithLp.toLp 2 (leftTranslate (transvection h01 (1 : ZMod 3)) F - F)‖ ≤
      ε * ‖WithLp.toLp 2 F‖)
    (h₄ : ‖WithLp.toLp 2 (leftTranslate (transvection h01.symm (1 : ZMod 3)) F - F)‖ ≤
      ε * ‖WithLp.toLp 2 F‖) (x : ZMod 3) :
    ‖WithLp.toLp 2 (leftTranslate (transvection h02 x) F - F)‖ ^ 2 ≤
      116 * ε * ‖WithLp.toLp 2 F‖ ^ 2 := by
  have ht₁ : ∀ v, transvection h01 (1 : ZMod 3) * columnTransvection h02 h12 v =
      columnTransvection h02 h12 (planeTransvecFst v) * transvection h01 1 := fun v => by
    simpa [planeTransvecFst] using transvection_mul_columnTransvection h01 h02 h12 1 v
  have ht₂ : ∀ v, transvection h01.symm (1 : ZMod 3) * columnTransvection h02 h12 v =
      columnTransvection h02 h12 (planeTransvecSnd v) * transvection h01.symm 1 := fun v => by
    simpa [planeTransvecSnd] using transvection_mul_columnTransvection_swap h01 h02 h12 1 v
  have key := sq_norm_toLp_leftTranslate_sub_le_of_almost_invariant
    (columnTransvection h02 h12) (columnTransvection_add h02 h12) (transvection h01 1)
    (transvection h01.symm 1) ht₁ ht₂ F hε0 hε1 (by rw [columnTransvection_fst]; exact h₁)
    (by rw [columnTransvection_snd]; exact h₂) h₃ h₄ (x, 0)
  rw [columnTransvection_fst] at key
  exact key

end MathlibExtTest.GroupTheory.PropertyT.FinitePlaneRelative

end
