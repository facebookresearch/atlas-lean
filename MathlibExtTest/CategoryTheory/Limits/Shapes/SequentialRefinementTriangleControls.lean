/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementNativeHomotopyCoherence
public import MathlibExtTest.CategoryTheory.Limits.Shapes.SequentialRefinementHomotopyControls
meta import Lean.Elab.Tactic.Omega

/-!
# Actual integer and mod-four controls of transitive refinement coherence

The original constant tower is refined through indices 2n,3n,4n. The direct
signed homotopy reads negative two on the unit diagonal, equal to the two
transported signed intervals. Over mod four this value is nonzero two and is
killed by the original nonmonic scalar-two coefficient; its coefficient
square remains the actual coherent refinement square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence
open MathlibExtTest.SequentialSubsequenceInteger MathlibExtTest.SequentialRefinementHomotopyControls

namespace MathlibExtTest.SequentialRefinementTriangleControls

/-- **Original quadruple index selection.**
$t(n)=4n$ selects every fourth original natural stage.

Source: derived here.
-/
def quadrupleIndex (n : ℕ) : ℕ := 4 * n

/-- **Monotonicity of the actual quadruple index map.**
For $n\le m$ in $\mathbb N$, $4n\le4m$.

Source: derived here.
-/
theorem quadrupleIndex_monotone : Monotone quadrupleIndex := by
  intro n m h
  exact Nat.mul_le_mul_left 4 h

/-- **Original triple-to-quadruple refinement.**
For every $n\in\mathbb N$, $3n\le4n$ for the actual sparse index maps.

Source: derived here.
-/
theorem triple_le_quadruple : ∀ n, tripleIndex n ≤ quadrupleIndex n := by
  intro n
  dsimp [tripleIndex, quadrupleIndex]
  omega

/-- **Transitive even-to-quadruple refinement.**
For every $n$, $2n\le4n$ is the transitive inequality through the actual stage $3n$.

Source: derived here.
-/
theorem even_le_quadruple : ∀ n, evenIndex n ≤ quadrupleIndex n :=
  fun n => (even_le_triple n).trans (triple_le_quadruple n)

/-- **Actual integer homotopies satisfy the transported refinement triangle.**
For the original integer constant tower $T$ and $r=2n\le s=3n\le t=4n$,
$H_{t,r}=H_{s,r}+H_{t,s};P\beta_{s,r}$ on the original even-subsequence product.

Source: derived here.
-/
theorem integer_triangle :
    refinementHomotopy T evenIndex quadrupleIndex
      evenIndex_monotone quadrupleIndex_monotone even_le_quadruple =
    refinementHomotopy T evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple +
      refinementHomotopy T tripleIndex quadrupleIndex
        tripleIndex_monotone quadrupleIndex_monotone triple_le_quadruple ≫
        sequentialProductMap (towerRefinement T evenIndex tripleIndex
          evenIndex_monotone tripleIndex_monotone even_le_triple) :=
  refinementHomotopy_triangle T evenIndex tripleIndex quadrupleIndex
    evenIndex_monotone tripleIndex_monotone quadrupleIndex_monotone
    even_le_triple triple_le_quadruple

/-- **The actual direct integer homotopy reads negative two.**
For $T,r=2n,t=4n$ and $H_{t,r}$ as above,
$\Delta_Z;H_{t,r};\pi_1=-2\,\mathrm{id}_Z$.
The same original unit diagonal and selected coordinate are used.

Source: derived here.
-/
theorem integer_direct_unit :
    constantDiagonal Z ≫ refinementHomotopy T evenIndex quadrupleIndex
      evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1 =
        -((2 : ℕ) • 𝟙 Z) := by
  simpa [evenIndex, quadrupleIndex] using
    constantDiagonal_refinementHomotopy Z evenIndex quadrupleIndex
      evenIndex_monotone quadrupleIndex_monotone even_le_quadruple 1

/-- **The actual direct integer unit value is negative two.**
For the same $T,r,t$, $(\Delta_Z;H_{t,r};\pi_1)(1)=-2$ in $\mathbb Z$.

Source: derived here.
-/
theorem integer_direct_value :
    (constantDiagonal Z ≫ refinementHomotopy T evenIndex quadrupleIndex
      evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1) (1 : ℤ) = -2 := by
  simpa only [integer_direct_unit] using
    (by decide : (-((2 : ℕ) • 𝟙 Z) : Z ⟶ Z) (1 : ℤ) = -2)

/-- **The two transported integer intervals have the same actual unit value.**
For the actual stages $2n\le3n\le4n$, the transported sum
$(\Delta_Z;(H_{3n,2n}+H_{4n,3n};P\beta_{3n,2n});\pi_1)(1)=-2$.
This follows from the earned homotopy triangle, not an assumed readback.

Source: derived here.
-/
theorem integer_two_stage_value :
    (constantDiagonal Z ≫ (refinementHomotopy T evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple +
      refinementHomotopy T tripleIndex quadrupleIndex
        tripleIndex_monotone quadrupleIndex_monotone triple_le_quadruple ≫
        sequentialProductMap (towerRefinement T evenIndex tripleIndex
          evenIndex_monotone tripleIndex_monotone even_le_triple)) ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1) (1 : ℤ) = -2 := by
  rw [← integer_triangle]
  exact integer_direct_value

/-- **The actual direct mod-four triangle reader is scalar negative two.**
For $M=\mathbb Z/4$, its original constant tower $T_M$, $r=2n$ and $t=4n$,
$\Delta_M;H_{t,r};\pi_1=-2\,\mathrm{id}_M$.

Source: derived here.
-/
theorem modFour_direct_unit :
    constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex quadrupleIndex
        evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1 =
      -((2 : ℕ) • 𝟙 SequentialSubsequenceModFour.M) := by
  simpa [evenIndex, quadrupleIndex] using
    constantDiagonal_refinementHomotopy SequentialSubsequenceModFour.M evenIndex quadrupleIndex
      evenIndex_monotone quadrupleIndex_monotone even_le_quadruple 1

/-- **The actual mod-four direct unit value is two.**
For the same original $M,T_M,r,t$, $(\Delta_M;H_{t,r};\pi_1)(1)=2$.

Source: derived here.
-/
theorem modFour_direct_value :
    (constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex quadrupleIndex
        evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) (1 : ZMod 4) = 2 := by
  simpa only [modFour_direct_unit] using
    (by decide : (-((2 : ℕ) • 𝟙 SequentialSubsequenceModFour.M) :
      SequentialSubsequenceModFour.M ⟶ SequentialSubsequenceModFour.M) (1 : ZMod 4) = 2)

/-- **The actual mod-four direct unit value is nonzero.**
For the original $M,T_M,r,t$ above, $(\Delta_M;H_{t,r};\pi_1)(1)\ne0$,
since its independently proved value is two in $\mathbb Z/4$.

Source: derived here.
-/
theorem modFour_direct_nonzero :
    (constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex quadrupleIndex
        evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) (1 : ZMod 4) ≠ 0 := by
  rw [modFour_direct_value]
  decide

/-- **The original nonmonic scalar-two coefficient kills the nonzero triangle unit.**
For $M=\mathbb Z/4$, the actual unit value two of the direct homotopy is sent to
zero by $\tau_2=2\,\mathrm{id}_M$. The source value is independently nonzero
(by modFour_direct_nonzero).

Source: derived here.
-/
theorem modFour_scalarTwo_kills_direct_value :
    ((constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex quadrupleIndex
        evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) ≫
      SequentialSubsequenceModFour.scalarTwo) (1 : ZMod 4) = 0 := by
  simpa only [AddCommGrpCat.comp_apply, modFour_direct_value,
    SequentialSubsequenceModFour.scalarTwo] using (by decide : (2 : ℕ) • (2 : ZMod 4) = 0)

end MathlibExtTest.SequentialRefinementTriangleControls
