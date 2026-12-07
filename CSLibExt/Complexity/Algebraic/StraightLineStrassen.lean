/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineProgram
public import CSLibExt.Complexity.Algebraic.MatrixMultiplication
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Strassen's algorithm as a straight-line program

Strassen's algorithm multiplies two $2 \times 2$ matrices over a ring with seven multiplications
and eighteen additions and subtractions. Written as a straight-line program, its run charges
twenty-five ticks and its compiled circuit has twenty-five gates. Multiplication need not be
commutative, so over the ring of $m \times m$ matrices the same program is one level of
Strassen's recursion for $2m \times 2m$ matrices: seven products and eighteen sums or differences
of $m \times m$ blocks.

## Cost model

As for straight-line programs: each ring addition, subtraction and multiplication is one tick;
constants, input reads and reads of earlier results are free. Over a ring of blocks, one tick is
one block operation.

## References

* M. Bläser, *Fast Matrix Multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Section 1 (the seven products and the four entries) and Proposition 1.1.
* V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik 13 (1969).
-/

set_option autoImplicit false

universe u

namespace Cslib.Complexity.Algebraic

open Cslib.Algorithms.Lean

@[expose] public section

namespace StraightLineProgram

/-- **Strassen's straight-line program.** Over $R$, with inputs the entries $x_{ik}$ and
$y_{kj}$ of two $2 \times 2$ matrices and outputs the entries $z_{ij}$ of a $2 \times 2$ matrix,
the program computes, in this order,
$p_1 = (x_{11} + x_{22})(y_{11} + y_{22})$, $p_2 = (x_{21} + x_{22}) y_{11}$,
$p_3 = x_{11}(y_{12} - y_{22})$, $p_4 = x_{22}(y_{21} - y_{11})$,
$p_5 = (x_{11} + x_{12}) y_{22}$, $p_6 = (x_{21} - x_{11})(y_{11} + y_{12})$,
$p_7 = (x_{12} - x_{22})(y_{21} + y_{22})$, then
$z_{11} = ((p_1 + p_4) - p_5) + p_7$, $z_{12} = p_3 + p_5$, $z_{21} = p_2 + p_4$ and
$z_{22} = ((p_1 + p_3) - p_2) + p_6$: ten additions or subtractions, seven multiplications and
eight more additions or subtractions, one step each. Indices $1, 2$ are positions $0, 1$. -/
def strassenProgram (R : Type u) :
    StraightLineProgram R ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2) 0 :=
  -- p₁: steps 0, 1, 2
  .step (.add (.input (.inl (0, 0))) (.input (.inl (1, 1)))) <|
  .step (.add (.input (.inr (0, 0))) (.input (.inr (1, 1)))) <|
  .step (.mul (.node 0) (.node 1)) <|
  -- p₂: steps 3, 4
  .step (.add (.input (.inl (1, 0))) (.input (.inl (1, 1)))) <|
  .step (.mul (.node 3) (.input (.inr (0, 0)))) <|
  -- p₃: steps 5, 6
  .step (.sub (.input (.inr (0, 1))) (.input (.inr (1, 1)))) <|
  .step (.mul (.input (.inl (0, 0))) (.node 5)) <|
  -- p₄: steps 7, 8
  .step (.sub (.input (.inr (1, 0))) (.input (.inr (0, 0)))) <|
  .step (.mul (.input (.inl (1, 1))) (.node 7)) <|
  -- p₅: steps 9, 10
  .step (.add (.input (.inl (0, 0))) (.input (.inl (0, 1)))) <|
  .step (.mul (.node 9) (.input (.inr (1, 1)))) <|
  -- p₆: steps 11, 12, 13
  .step (.sub (.input (.inl (1, 0))) (.input (.inl (0, 0)))) <|
  .step (.add (.input (.inr (0, 0))) (.input (.inr (0, 1)))) <|
  .step (.mul (.node 11) (.node 12)) <|
  -- p₇: steps 14, 15, 16
  .step (.sub (.input (.inl (0, 1))) (.input (.inl (1, 1)))) <|
  .step (.add (.input (.inr (1, 0))) (.input (.inr (1, 1)))) <|
  .step (.mul (.node 14) (.node 15)) <|
  -- z₁₁: steps 17, 18, 19
  .step (.add (.node 2) (.node 8)) <|
  .step (.sub (.node 17) (.node 10)) <|
  .step (.add (.node 18) (.node 16)) <|
  -- z₁₂: step 20; z₂₁: step 21
  .step (.add (.node 6) (.node 10)) <|
  .step (.add (.node 4) (.node 8)) <|
  -- z₂₂: steps 22, 23, 24
  .step (.add (.node 2) (.node 6)) <|
  .step (.sub (.node 22) (.node 4)) <|
  .step (.add (.node 23) (.node 13)) <|
  .ret fun
    | (0, 0) => .node 19
    | (0, 1) => .node 20
    | (1, 0) => .node 21
    | (1, 1) => .node 24

/-- **Steps of Strassen's program.** Strassen's straight-line program has twenty-five steps. -/
theorem length_strassenProgram (R : Type u) : (strassenProgram R).length = 25 := by
  rfl

/-- **Multiplications of Strassen's program.** Strassen's straight-line program has exactly seven
multiplication steps. -/
theorem mulCount_strassenProgram (R : Type u) : (strassenProgram R).mulCount = 7 := by
  rfl

/-- **Additions of Strassen's program.** Strassen's straight-line program has exactly eighteen
addition and subtraction steps. -/
theorem addSubCount_strassenProgram (R : Type u) : (strassenProgram R).addSubCount = 18 := by
  rfl

/-- **Strassen's program multiplies $2 \times 2$ matrices.** Let $R$ be a ring, not necessarily
commutative. For all $2 \times 2$ matrices $x, y$ over $R$ and all $i, j$, the run of Strassen's
straight-line program on the entries of $x$ and $y$ returns $(xy)_{ij}$ at the output $(i, j)$. -/
theorem run_strassenProgram {R : Type u} [Ring R] (x y : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) :
    ((strassenProgram R).run (matrixInput x y) Fin.elim0).ret (i, j) = (x * y) i j := by
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ((x 0 0 + x 1 1) * (y 0 0 + y 1 1) + x 1 1 * (y 1 0 - y 0 0) -
      (x 0 0 + x 0 1) * y 1 1 + (x 0 1 - x 1 1) * (y 1 0 + y 1 1)) =
      x 0 0 * y 0 0 + x 0 1 * y 1 0
    noncomm_ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (x 0 0 * (y 0 1 - y 1 1) + (x 0 0 + x 0 1) * y 1 1) =
      x 0 0 * y 0 1 + x 0 1 * y 1 1
    noncomm_ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ((x 1 0 + x 1 1) * y 0 0 + x 1 1 * (y 1 0 - y 0 0)) =
      x 1 0 * y 0 0 + x 1 1 * y 1 0
    noncomm_ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ((x 0 0 + x 1 1) * (y 0 0 + y 1 1) + x 0 0 * (y 0 1 - y 1 1) -
      (x 1 0 + x 1 1) * y 0 0 + (x 1 0 - x 0 0) * (y 0 0 + y 0 1)) =
      x 1 0 * y 0 1 + x 1 1 * y 1 1
    noncomm_ring

/-- **Ticks of Strassen's program.** Let $R$ have addition, subtraction and multiplication. On
every input assignment, the run of Strassen's straight-line program charges exactly twenty-five
ticks. -/
theorem time_run_strassenProgram {R : Type u} [Add R] [Sub R] [Mul R]
    (x : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → R) :
    ((strassenProgram R).run x Fin.elim0).time = 25 := by
  rw [time_run, length_strassenProgram]

/-- **Size of Strassen's circuit.** The compiled circuit of Strassen's straight-line program has
exactly twenty-five gates. -/
theorem size_toCircuit_strassenProgram (R : Type u) : (strassenProgram R).toCircuit.size = 25 := by
  rw [size_toCircuit, length_strassenProgram]

/-- **Strassen's circuit multiplies $2 \times 2$ matrices.** Let $R$ be a ring, not necessarily
commutative. For all $2 \times 2$ matrices $x, y$ over $R$ and all $i, j$, the compiled circuit
of Strassen's straight-line program, evaluated on the entries of $x$ and $y$, has value
$(xy)_{ij}$ at the output $(i, j)$. -/
theorem evaluate_toCircuit_strassenProgram {R : Type u} [Ring R]
    (x y : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (strassenProgram R).toCircuit.evaluate (matrixInput x y) (i, j) = (x * y) i j := by
  rw [evaluate_toCircuit]
  exact run_strassenProgram x y i j

/-- **Strassen's circuit computes the matrix product.** For every field $F$, the compiled circuit
of Strassen's straight-line program over $F$ computes the product of two $2 \times 2$ matrices. -/
theorem isMatrixMultiplication_toCircuit_strassenProgram (F : Type u) [Field F] :
    IsMatrixMultiplication (m := 2) (r := 2) (n := 2) (strassenProgram F).toCircuit := by
  intro A B i j
  exact evaluate_toCircuit_strassenProgram A B i j

/-- **One level of Strassen's recursion.** Let $S$ be a ring and $m \in \mathbb{N}$, and let $a$
and $b$ be $2 \times 2$ matrices whose entries are $m \times m$ matrices over $S$. Run Strassen's
straight-line program over the ring of $m \times m$ matrices on the entries of $a$ and $b$: the
four returned blocks assemble to the product of the $2m \times 2m$ matrices with blocks $a_{ik}$
and $b_{kj}$. The run uses seven products and eighteen sums or differences of $m \times m$
blocks. -/
theorem fromBlocks_run_strassenProgram {S : Type u} [Ring S] {m : ℕ}
    (a b : Matrix (Fin 2) (Fin 2) (Matrix (Fin m) (Fin m) S)) :
    Matrix.fromBlocks
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 1))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 1)) =
      Matrix.fromBlocks (a 0 0) (a 0 1) (a 1 0) (a 1 1) *
        Matrix.fromBlocks (b 0 0) (b 0 1) (b 1 0) (b 1 1) := by
  rw [Matrix.fromBlocks_multiply]
  have h00 := run_strassenProgram a b 0 0
  have h01 := run_strassenProgram a b 0 1
  have h10 := run_strassenProgram a b 1 0
  have h11 := run_strassenProgram a b 1 1
  rw [h00, h01, h10, h11]
  congr 1 <;> rw [Matrix.mul_apply, Fin.sum_univ_two]

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
