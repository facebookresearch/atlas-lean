/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RegularSequenceRepresentation
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Matrix.Notation

namespace MetaMathlibExt

open Matrix

/-! ### The digit-matrix product reads `Nat.digits` least significant digit first -/

/-- Two integer matrices that do not commute, for the binary digits `0` and `1`. -/
def noncommutingDigits : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 1; 0, 1], !![1, 0; 1, 1]]

-- `2` is `10` in base 2: `n₁ = 1`, `n₀ = 0`, so the product is `M₀ M₁`.
example : kDigitMatrixProd 2 noncommutingDigits 2 =
    noncommutingDigits 0 * noncommutingDigits 1 := by
  simp [kDigitMatrixProd]

example : kDigitMatrixProd 2 noncommutingDigits 2 = !![2, 1; 1, 1] := by
  simp [kDigitMatrixProd, noncommutingDigits]

-- The opposite order gives a different matrix.
example : kDigitMatrixProd 2 noncommutingDigits 2 ≠
    noncommutingDigits 1 * noncommutingDigits 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [kDigitMatrixProd, noncommutingDigits] at h00

-- `6` is `110` in base 2: the product is `M₀ M₁ M₁`.
example : kDigitMatrixProd 2 noncommutingDigits 6 =
    noncommutingDigits 0 * noncommutingDigits 1 * noncommutingDigits 1 := by
  simp [kDigitMatrixProd, mul_assoc]

-- `5` is `12` in base 3: the product is `M₂ M₁`, for any family of digit matrices.
example (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) : kDigitMatrixProd 3 M 5 = M 2 * M 1 := by
  simp [kDigitMatrixProd]

-- `n = 0` has the empty expansion, whose product is the identity matrix.
example : kDigitMatrixProd 2 noncommutingDigits 0 = 1 :=
  kDigitMatrixProd_zero 2 noncommutingDigits

-- So a linear representation gives `f 0 = v w`.
example {k r : ℕ} (f : ℕ → ℤ) (v w : Fin r → ℤ) (M : Fin k → Matrix (Fin r) (Fin r) ℤ)
    (hf : ∀ n, f n = v ⬝ᵥ (kDigitMatrixProd k M n *ᵥ w)) : f 0 = v ⬝ᵥ w := by
  simpa using hf 0

/-! ### Krenn and Shallit's representation of the binary digit sum (Section 1.4) -/

/-- The digit matrices `M₀ = I` and `M₁ = [[0, -1], [1, 2]]` of Krenn and Shallit's linear
representation of the number of `1`s in the binary expansion. -/
def digitSumMatrices (R : Type*) [CommRing R] : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![1, !![0, -1; 1, 2]]

theorem digitSumMatrices_mulVec (R : Type*) [CommRing R] (n : ℕ) :
    kDigitMatrixProd 2 (digitSumMatrices R) n *ᵥ ![1, 0] =
      ![1 - ((Nat.digits 2 n).sum : R), ((Nat.digits 2 n).sum : R)] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [kDigitMatrixProd_of_ne_zero le_rfl _ hn.ne', ← mulVec_mulVec,
        ih (n / 2) (Nat.div_lt_self hn one_lt_two),
        Nat.digits_eq_cons_digits_div one_lt_two hn.ne', List.sum_cons]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hd : (⟨n % 2, Nat.mod_lt n (by omega)⟩ : Fin 2) = 0 := Fin.ext h
        rw [hd, h]
        simp [digitSumMatrices]
      · have hd : (⟨n % 2, Nat.mod_lt n (by omega)⟩ : Fin 2) = 1 := Fin.ext h
        rw [hd, h]
        ext i
        fin_cases i
        · simp [digitSumMatrices, mulVec, dotProduct, Fin.sum_univ_two]
        · simp [digitSumMatrices, mulVec, dotProduct, Fin.sum_univ_two]
          ring

/-- Krenn and Shallit's linear representation `v = [0 1]`, `M₀ = I`, `M₁ = [[0, -1], [1, 2]]`,
`w = [1 0]ᵀ` of the binary digit sum, checked for every `n`. -/
theorem binaryDigitSum_eq (R : Type*) [CommRing R] (n : ℕ) :
    ((Nat.digits 2 n).sum : R) =
      ![0, 1] ⬝ᵥ (kDigitMatrixProd 2 (digitSumMatrices R) n *ᵥ ![1, 0]) := by
  rw [digitSumMatrices_mulVec]
  simp [dotProduct, Fin.sum_univ_two]

theorem hasKLinearRepresentation_binaryDigitSum (R : Type*) [CommRing R] :
    HasKLinearRepresentation 2 (fun n => ((Nat.digits 2 n).sum : R)) :=
  ⟨le_rfl, 2, ![0, 1], ![1, 0], digitSumMatrices R, binaryDigitSum_eq R⟩

-- Over `ℤ`, the integer API of `MathlibExt.Combinatorics.Words.RegularSequence`.
example : IsKRegularSequence 2 (fun n => ((Nat.digits 2 n).sum : ℤ)) :=
  (hasKLinearRepresentation_binaryDigitSum ℤ).isKRegularSequenceOver

-- Over a field, the span of the 2-kernel is finite-dimensional.
example : FiniteDimensional ℚ
    (Submodule.span ℚ (kKernel 2 (fun n => ((Nat.digits 2 n).sum : ℚ)))) :=
  (isKRegularSequenceOver_iff_finiteDimensional.1
    (isKRegularSequenceOver_iff_hasKLinearRepresentation.2
      (hasKLinearRepresentation_binaryDigitSum ℚ))).2

/-! ### The number of digits: a representation that uses the canonical expansion -/

theorem digitCount_mulVec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    kDigitMatrixProd k (fun _ => !![(1 : ℤ), 1; 0, 1]) n *ᵥ ![0, 1] =
      ![((Nat.digits k n).length : ℤ), 1] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [kDigitMatrixProd_of_ne_zero hk _ hn.ne', ← mulVec_mulVec,
        ih (n / k) (Nat.div_lt_self hn (by omega)),
        Nat.digits_eq_cons_digits_div (by omega) hn.ne', List.length_cons]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The number of base-`k` digits of `n` (zero for `n = 0`) has the linear representation
`v = [1 0]`, `M_d = [[1, 1], [0, 1]]` for every digit `d`, `w = [0 1]ᵀ`. -/
theorem digitCount_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((Nat.digits k n).length : ℤ) =
      ![1, 0] ⬝ᵥ (kDigitMatrixProd k (fun _ => !![(1 : ℤ), 1; 0, 1]) n *ᵥ ![0, 1]) := by
  rw [digitCount_mulVec hk]
  simp [dotProduct, Fin.sum_univ_two]

example {k : ℕ} (hk : 2 ≤ k) :
    IsKRegularSequence k (fun n => ((Nat.digits k n).length : ℤ)) :=
  HasKLinearRepresentation.isKRegularSequenceOver
    ⟨hk, 2, ![1, 0], ![0, 1], fun _ => !![1, 1; 0, 1], digitCount_eq hk⟩

-- At `n = 0` the expansion is empty and the value is `v w = 0`. Reading `0` as the one-digit
-- word `0` would give `v M₀ w = 1` instead: this representation is not invariant under leading
-- zeros, so the canonical expansion matters.
example : ((Nat.digits 2 0).length : ℤ) = ![1, 0] ⬝ᵥ ![0, 1] := by
  simp [dotProduct]

example : ![(1 : ℤ), 0] ⬝ᵥ (!![(1 : ℤ), 1; 0, 1] *ᵥ ![0, 1]) = 1 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

/-! ### Boundary and compatibility checks -/

example {R : Type*} [CommRing R] (f : ℕ → R) : ¬ HasKLinearRepresentation 1 f := fun h => by
  have := h.1
  omega

-- A `k`-regular sequence over a field has a linear representation.
example (c : ℚ) : HasKLinearRepresentation 2 (fun _ => c) := by
  refine isKRegularSequenceOver_iff_hasKLinearRepresentation.1 ⟨le_rfl, Submodule.fg_span ?_⟩
  apply Set.Finite.subset (Set.finite_singleton (fun _ : ℕ => c))
  rintro g ⟨e, i, -, rfl⟩
  rfl

-- Over `ℤ`, linear representations characterize the integer API's `k`-regular sequences.
example (k : ℕ) (f : ℕ → ℤ) : IsKRegularSequence k f ↔ HasKLinearRepresentation k f :=
  ⟨IsKRegularSequenceOver.hasKLinearRepresentation,
    HasKLinearRepresentation.isKRegularSequenceOver⟩

end MetaMathlibExt
