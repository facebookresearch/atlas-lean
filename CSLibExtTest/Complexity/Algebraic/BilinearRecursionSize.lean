/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.BilinearRecursionSize

/-!
# Tests for recursive bilinear circuit gate counts
-/

set_option autoImplicit false

universe u

namespace Cslib.Complexity.Algebraic

/-- The rank-one term whose three factors are zero: a fixture for the size lemmas, which hold
for every list of terms. -/
private def zeroTerm (F : Type u) [Field F] (q : ℕ) :
    MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

#check @blockEncoder_size
#check @blockDecoder_size
#check @recursiveCircuit_size_zero
#check @recursiveCircuit_size_succ
#check @recursiveCircuit_size_closed
#check @recursiveCircuit_size_le

example {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) :
    (recursiveCircuit terms 1).size = terms.length + 6 * terms.length * q ^ 2 := by
  simpa using recursiveCircuit_size_succ terms 0

example {F : Type u} [Field F] (k : ℕ) :
    (recursiveCircuit (List.replicate 7 (zeroTerm F 2)) k).size + 168 * 4 ^ k ≤
      169 * 7 ^ k := by
  have hlen : (List.replicate 7 (zeroTerm F 2)).length ≤ 7 := by simp
  have h42 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  have h := recursiveCircuit_size_le _ hlen (show 2 ^ 2 < 7 by decide) k
  rw [h42] at h
  norm_num at h
  exact h

example {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) :
    ((terms.length : ℤ) - (q : ℤ) ^ 2) * ((recursiveCircuit terms 0).size : ℤ) +
        6 * terms.length * (q : ℤ) ^ 2 * (q : ℤ) ^ (2 * 0) =
      ((terms.length : ℤ) - (q : ℤ) ^ 2 + 6 * terms.length * (q : ℤ) ^ 2) *
        (terms.length : ℤ) ^ 0 :=
  recursiveCircuit_size_closed terms 0

-- Seven terms at `q = 2`: 175 gates at level 1 and 1897 at level 2.
example {F : Type u} [Field F] :
    (recursiveCircuit (List.replicate 7 (zeroTerm F 2)) 1).size = 175 := by
  rw [recursiveCircuit_size_succ]
  simp

example {F : Type u} [Field F] :
    (recursiveCircuit (List.replicate 7 (zeroTerm F 2)) 2).size = 1897 := by
  rw [recursiveCircuit_size_succ, recursiveCircuit_size_succ]
  simp

#check @recursiveCircuit_size_of_length_eq

-- Equal-root case `t = q ^ 2`, where the division-free identity reads `384 = 384` at
-- `q = 2, k = 1`: the size is `(1 + 6 * 4) * 4 = 100`.
example {F : Type u} [Field F] :
    (recursiveCircuit (List.replicate 4 (zeroTerm F 2)) 1).size = 100 := by
  rw [recursiveCircuit_size_of_length_eq _ (by simp)]
  simp

-- Equal-root case at `q = 1` with one term: the size grows linearly, `1 + 6 k`.
example {F : Type u} [Field F] (k : ℕ) :
    (recursiveCircuit [zeroTerm F 1] k).size = 1 + 6 * k := by
  rw [recursiveCircuit_size_of_length_eq _ (by simp)]
  simp

#check @IsMatrixMultiplication.exists_size_le_of_le

example {F : Type u} [Field F] (c : MatrixArithmeticCircuit F 4 4 4)
    (hc : IsMatrixMultiplication c) :
    ∃ c' : MatrixArithmeticCircuit F 3 3 3, IsMatrixMultiplication c' ∧
      c'.size ≤ c.size :=
  IsMatrixMultiplication.exists_size_le_of_le (by norm_num) hc

-- Padding a correct `4`-by-`4` circuit, built from the seven-term recursion, down to `3`-by-`3`.
example {F : Type u} [Field F] :
    ∃ c : MatrixArithmeticCircuit F 3 3 3, IsMatrixMultiplication c ∧
      c.size + 168 * 4 ^ 2 ≤ 169 * 7 ^ 2 := by
  obtain ⟨terms, -, h⟩ := exists_strassen_recursiveCircuit F
  obtain ⟨c, hc, hsize⟩ :=
    IsMatrixMultiplication.exists_size_le_of_le (show 3 ≤ 2 ^ 2 by norm_num) (h 2).1
  exact ⟨c, hc, le_trans (Nat.add_le_add_right hsize _) (h 2).2⟩

#check @recursiveCircuit_size_le_rpow

example {F : Type u} [Field F] (k : ℕ) :
    ((recursiveCircuit (List.replicate 7 (zeroTerm F 2)) k).size : ℝ) ≤
      (1 + 6 * 7 * 2 ^ 2) * ((2 ^ k : ℕ) : ℝ) ^ Real.logb 2 7 :=
  recursiveCircuit_size_le_rpow _ (by norm_num) (by simp) (by decide) k

#check @exists_circuit_size_le_rpow_of_rank
#check @exists_strassen_recursiveCircuit

example {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : MatrixArithmeticCircuit F n n n, IsMatrixMultiplication c ∧
      (c.size : ℝ) ≤ 7 * (1 + 6 * 7 * 2 ^ 2) * (n : ℝ) ^ Real.logb 2 7 :=
  exists_circuit_size_le_rpow_of_rank (by norm_num) (by decide)
    (MatrixMultiplicationExponent.squareMatrixMultiplicationTensor_rank_le_seven F)
    hn

example {F : Type u} [Field F] :
    ∃ terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate 2 2)
      (MatrixMultiplicationExponent.MatrixCoordinate 2 2)
      (MatrixMultiplicationExponent.MatrixCoordinate 2 2)),
      terms.length ≤ 7 ∧
      IsMatrixMultiplication (recursiveCircuit terms 1) ∧
        (recursiveCircuit terms 1).size + 168 * 4 ^ 1 ≤ 169 * 7 ^ 1 := by
  obtain ⟨terms, hlength, h⟩ := exists_strassen_recursiveCircuit F
  exact ⟨terms, hlength, h 1⟩

#check @squareMatrixMultiplicationCircuitExponent_le_logb

example {F : Type u} [Field F] :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal (Real.logb 2 7) :=
  squareMatrixMultiplicationCircuitExponent_le_logb (by norm_num) (by decide)
    (MatrixMultiplicationExponent.squareMatrixMultiplicationTensor_rank_le_seven F)

#check @matrixMultiplicationExponent_le_logb

example {F : Type u} [Field F] [Infinite F] :
    MatrixMultiplicationExponent.matrixMultiplicationExponent F ≤
      ENNReal.ofReal (Real.logb 2 7) :=
  matrixMultiplicationExponent_le_logb (by norm_num) (by decide)
    (MatrixMultiplicationExponent.squareMatrixMultiplicationTensor_rank_le_seven F)

end Cslib.Complexity.Algebraic
