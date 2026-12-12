/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.TensorGSVD
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks on matched tensors and signed angular coordinates -/

public section

open TensorGSVD Matrix
open scoped Kronecker NNReal

namespace TensorGSVDTest

noncomputable section

private abbrev J := Fin 2 × Unit

private def v : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 0, 4 / 5]
private def w : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(3 / 4); 0, 5 / 4]

private def rightX : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := v
  inv := w
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [v, w, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [v, w, Matrix.mul_apply, Fin.sum_univ_two]

-- Unit columns need not be mutually orthogonal, and the inverse transpose is not the primal.
example : (rightX.valᵀ * rightX.val) 0 1 = 3 / 5 ∧ rightX.invᵀ 1 0 = -(3 / 4) := by
  norm_num [rightX, v, w, Matrix.mul_apply, Fin.sum_univ_two]

private def rightRow : (Matrix J J ℝ)ˣ where
  val := of fun i j => v i.1 j.1
  inv := of fun i j => w i.1 j.1
  val_inv := by
    ext ⟨i, u⟩ ⟨j, z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [v, w, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]
  inv_val := by
    ext ⟨i, u⟩ ⟨j, z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [v, w, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]

-- The row GSVD and both column-mode GSVDs below describe the very same pair of arrays.
-- Each array has Frobenius norm 5. A negative sign in the singleton-mode basis is intentional.
private def s : Fin 2 → ℝ := ![4, 3]
private def t : Fin 2 → ℝ := ![3, 4]
private def data (d : Fin 2 → ℝ) : Array₃ (Fin 2) (Fin 2) Unit := fun k x _ => d k * v x k

private def rowFrame : Matrix (Fin 2) J ℝ := of fun k a => (1 : Matrix (Fin 2) _ ℝ) k a.1
private def xFrame : Matrix (Fin 2 × Unit) (Fin 2) ℝ := of fun k a => (1 : Matrix (Fin 2) _ ℝ) k.1 a

private def rowG : Matrix.GSVD (rowMode (data s)) (rowMode (data t)) where
  left₁ := rowFrame
  left₂ := rowFrame
  right := rightRow
  σ₁ := fun a => s a.1
  σ₂ := fun a => t a.1
  gram₁ := by
    ext ⟨i,u⟩ ⟨j,z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [rowFrame, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, one_apply]
  gram₂ := by
    ext ⟨i,u⟩ ⟨j,z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [rowFrame, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, one_apply]
  normalized := by rintro ⟨j, _⟩; fin_cases j <;> norm_num [rightRow, v, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  pos₁ := by rintro ⟨j,_⟩; fin_cases j <;> norm_num [s]
  pos₂ := by rintro ⟨j,_⟩; fin_cases j <;> norm_num [t]
  decomp₁ := by
    ext k ⟨j, z⟩; cases z; fin_cases j <;> fin_cases k <;>
      norm_num [rowMode, data, rowFrame, rightRow, v, s, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap, one_apply, diagonal_apply]
  decomp₂ := by
    ext k ⟨j, z⟩; cases z; fin_cases j <;> fin_cases k <;>
      norm_num [rowMode, data, rowFrame, rightRow, v, t, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap, one_apply, diagonal_apply]

private def xG : Matrix.GSVD (xMode (data s)) (xMode (data t)) where
  left₁ := xFrame
  left₂ := xFrame
  right := rightX
  σ₁ := s
  σ₂ := t
  gram₁ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [xFrame, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap,
      one_apply]
  gram₂ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [xFrame, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap,
      one_apply]
  normalized := by intro j; fin_cases j <;> norm_num [rightX, v, Fin.sum_univ_two]
  pos₁ := by intro j; fin_cases j <;> norm_num [s]
  pos₂ := by intro j; fin_cases j <;> norm_num [t]
  decomp₁ := by ext ⟨k, z⟩ j; cases z; fin_cases k <;> fin_cases j <;>
    norm_num [xMode, data, xFrame, rightX, s, v, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap, one_apply, diagonal_apply]
  decomp₂ := by ext ⟨k, z⟩ j; cases z; fin_cases k <;> fin_cases j <;>
    norm_num [xMode, data, xFrame, rightX, t, v, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap, one_apply, diagonal_apply]

private def yFrame (d : Fin 2 → ℝ) : Matrix (Fin 2 × Fin 2) Unit ℝ :=
  of fun p _ => -(data d p.1 p.2 ()) / 5

private def yG : Matrix.GSVD (yMode (data s)) (yMode (data t)) where
  left₁ := yFrame s
  left₂ := yFrame t
  right := -1
  σ₁ := fun _ => 5
  σ₂ := fun _ => 5
  gram₁ := by
    ext i j; cases i; cases j
    norm_num [yFrame, data, s, v, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Function.swap, one_apply]
  gram₂ := by
    ext i j; cases i; cases j
    norm_num [yFrame, data, t, v, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Function.swap, one_apply]
  normalized := by intro j; cases j; norm_num [one_apply]
  pos₁ := by intro j; norm_num
  pos₂ := by intro j; norm_num
  decomp₁ := by ext ⟨k, x⟩ j; cases j; fin_cases k <;> fin_cases x <;>
    norm_num [yMode, yFrame, data, s, v, Matrix.mul_apply, Function.swap, diagonal_apply]
  decomp₂ := by ext ⟨k, x⟩ j; cases j; fin_cases k <;> fin_cases x <;>
    norm_num [yMode, yFrame, data, t, v, Matrix.mul_apply, Function.swap, diagonal_apply]

private def paired : Pair (data s) (data t) := ⟨rowG, xG, yG⟩

-- Calculate from the input arrays, not from proportionality or Theorem 1. An off-diagonal
-- entry would be nonzero if the normalized right basis were treated as orthogonal.
private theorem entries :
    paired.core₁ (0, ()) (0, ()) = -4 ∧ paired.core₂ (0, ()) (0, ()) = -3 ∧
    paired.core₁ (1, ()) (1, ()) = -3 ∧ paired.core₂ (1, ()) (1, ()) = -4 ∧
    paired.core₁ (0, ()) (1, ()) = 0 ∧ paired.core₂ (0, ()) (1, ()) = 0 := by
  norm_num [Pair.core₁, Pair.core₂, contract, analysisMap, paired, rowG, xG, yG,
    rightX, rowFrame, rowMode, data, s, t, v, w, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap, one_apply]

-- The signs distinguish a larger first weight, a smaller one, and an absent coordinate.
example :
    (∃ θ, coreAngle (paired.core₁ (0, ()) (0, ())) (paired.core₂ (0, ()) (0, ())) = some θ ∧
      0 < θ) ∧
    (∃ θ, coreAngle (paired.core₁ (1, ()) (1, ())) (paired.core₂ (1, ()) (1, ())) = some θ ∧
      θ < 0) ∧
    coreAngle (paired.core₁ (0, ()) (1, ())) (paired.core₂ (0, ()) (1, ())) = none := by
  obtain ⟨a,b,c,d,e,f⟩ := entries
  rw [a, b, c, d, e, f]
  norm_num [coreAngle, ratioAngle, ← Real.arctan_one, Real.arctan_lt_arctan_iff]

example : weightAngle 0 0 = none ∧ weightAngle 0 3 = some (-(Real.pi / 4)) ∧
    weightAngle 3 0 = some (Real.pi / 4) ∧ weightAngle 3 3 = some 0 := by
  norm_num [weightAngle, ratioAngle]

/-- Squared-norm shares distinguish coefficients of unequal magnitude, here $-3$ and $4$; their
signs play no role. -/
theorem squared_shares :
    let R : Matrix Unit (Fin 2) ℝ := of fun _ j => (![(-3 : ℝ), 4] : Fin 2 → ℝ) j
    significance R () 0 = 9 / 25 ∧ significance R () 1 = 16 / 25 := by
  norm_num [significance, Fin.sum_univ_two]

-- Applying the nonorthogonal change in both nonsingleton matched modes can produce a
-- signed off-diagonal coefficient even when the input is a single coordinate vector.
example :
    analysisMap rightX rightX (1, 0) (0, 0) = -(3 / 4) ∧
    analysisMap rightX rightX (1, 1) (0, 0) = 9 / 16 ∧
    (rightX.valᵀ ⊗ₖ rightX.valᵀ) (1, 1) (0, 0) = 9 / 25 := by
  norm_num [analysisMap, rightX, v, w, Matrix.kronecker_apply]

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
private def rotationUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := rotation
  inv := rotationᵀ
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]

private def rotatedIdentity :
    Matrix.GSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) where
  left₁ := rotation
  left₂ := rotation
  right := rotationUnit
  σ₁ := fun _ => 1
  σ₂ := fun _ => 1
  gram₁ := rotationUnit.inv_val
  gram₂ := rotationUnit.inv_val
  normalized := by intro j; fin_cases j <;> norm_num [rotationUnit, rotation, Fin.sum_univ_two]
  pos₁ := by simp
  pos₂ := by simp
  decomp₁ := by rw [diagonal_one, Matrix.mul_one]; exact rotationUnit.val_inv.symm
  decomp₂ := by rw [diagonal_one, Matrix.mul_one]; exact rotationUnit.val_inv.symm

-- Equal ratios allow more than signed permutations: both entries of the first column
-- of this admissible left frame are nonzero, unlike any signed coordinate basis vector.
example : rotatedIdentity.σ₁ 0 / rotatedIdentity.σ₂ 0 =
      rotatedIdentity.σ₁ 1 / rotatedIdentity.σ₂ 1 ∧
    rotatedIdentity.left₁ 0 0 ≠ 0 ∧ rotatedIdentity.left₁ 1 0 ≠ 0 := by
  norm_num [rotatedIdentity, rotation]

private abbrev Sq := Matrix (Fin 2) (Fin 2) ℝ

private def idFactors : Matrix.GSVD (1 : Sq) (1 : Sq) where
  left₁ := 1
  left₂ := 1
  right := 1
  σ₁ := fun _ => 1
  σ₂ := fun _ => 1
  gram₁ := by simp
  gram₂ := by simp
  normalized j := by fin_cases j <;> norm_num [Fin.sum_univ_two, one_apply]
  pos₁ := by simp
  pos₂ := by simp
  decomp₁ := by simp
  decomp₂ := by simp

private def mixed :
    MultiPair (d := fun _ : Unit => 2) (singleMode (1 : Sq)) (singleMode (1 : Sq)) :=
  { idFactors.toMultiPair with col := rotatedIdentity.toMultiPair.col }

-- The compatible choice gives the diagonal cores even with a nontrivial common rotation.
example :
    let m := rotatedIdentity.toMultiPair
    contract m.row.left₁ (singleMode (1 : Sq)) m.analysis = 1 ∧
    contract m.row.left₂ (singleMode (1 : Sq)) m.analysis = 1 := by
  simpa only [rotatedIdentity, diagonal_one] using rotatedIdentity.toMultiPair_cores

-- Independent choices at the repeated ratio give an off-diagonal entry in *both* actual
-- tensor cores, without invalidating reconstruction. The sole mode change is the rotation.
example :
    let A := singleMode (1 : Sq)
    let u := contract mixed.row.left₁ A mixed.analysis
    let v := contract mixed.row.left₂ A mixed.analysis
    u (fun _ => 0) (fun _ => 1) = -(4 / 5) ∧ v (fun _ => 0) (fun _ => 1) = -(4 / 5) ∧
    A = mixed.row.left₁ * u * mixed.synthesis ∧ A = mixed.row.left₂ * v * mixed.synthesis := by
  dsimp only
  have h := mixed.row.contract_entries mixed.analysis (fun _ => 0) (fun _ => 1)
  have hid : mixed.row.right.val = 1 := by
    change (1 : Sq).submatrix (Equiv.funUnique Unit (Fin 2)) (Equiv.funUnique Unit (Fin 2)) = 1
    exact submatrix_one_equiv _
  rw [hid, Matrix.transpose_one, Matrix.one_mul] at h
  have ha : mixed.analysis (fun _ => 0) (fun _ => 1) = -(4 / 5) := by
    change (∏ i : Unit, _) = _
    rw [Fintype.prod_unique]
    change rotation 0 1 = _
    norm_num [rotation]
  rw [ha] at h
  exact ⟨by simpa only [show mixed.row.σ₁ (fun _ => 0) = 1 by rfl, one_mul] using h.1,
    by simpa only [show mixed.row.σ₂ (fun _ => 0) = 1 by rfl, one_mul] using h.2,
    mixed.reconstruct⟩

-- A repeated ratio need not mean equal individual weights. Start from B = diag(26,7),
-- A = 2B and rotate both left frames. The new right columns are normalized *after*
-- rotation of the weighted columns; their lengths are 394/17 and 233/17.
private abbrev weights : Fin 2 → ℝ := ![26, 7]
private abbrev twice (d : Fin 2 → ℝ) (j : Fin 2) := 2 * d j
private abbrev wtA : Sq := diagonal (twice weights)
private abbrev wtB : Sq := diagonal weights

private def weighted : Matrix.GSVD wtA wtB where
  left₁ := 1
  left₂ := 1
  right := 1
  σ₁ := twice weights
  σ₂ := weights
  gram₁ := by simp
  gram₂ := by simp
  normalized := idFactors.normalized
  pos₁ := by intro i; fin_cases i <;> norm_num [twice, weights]
  pos₂ := by intro i; fin_cases i <;> norm_num [weights]
  decomp₁ := by simp
  decomp₂ := by simp

private abbrev q : Sq := !![15 / 17, -(8 / 17); 8 / 17, 15 / 17]
private abbrev adjusted : Fin 2 → ℝ := ![394 / 17, 233 / 17]
private def normalizedRight : Sqˣ where
  val := !![195 / 197, -(208 / 233); 28 / 197, 105 / 233]
  inv := !![105 * 197 / 26299, 208 * 197 / 26299; -(28 * 233 / 26299), 195 * 233 / 26299]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def renormalized : Matrix.GSVD wtA wtB where
  left₁ := q
  left₂ := q
  right := normalizedRight
  σ₁ := twice adjusted
  σ₂ := adjusted
  gram₁ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [q, Matrix.mul_apply, Fin.sum_univ_two]
  gram₂ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [q, Matrix.mul_apply, Fin.sum_univ_two]
  normalized := by intro i; fin_cases i <;> norm_num [normalizedRight, Fin.sum_univ_two]
  pos₁ := by intro i; fin_cases i <;> norm_num [twice, adjusted]
  pos₂ := by intro i; fin_cases i <;> norm_num [adjusted]
  decomp₁ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [wtA, weights, twice, adjusted, normalizedRight, q, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagonal_apply]
  decomp₂ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [wtB, weights, adjusted, normalizedRight, q, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagonal_apply]

example : (∀ i, renormalized.σ₁ i / renormalized.σ₂ i = 2) ∧
    renormalized.σ₂ 0 ≠ weighted.σ₂ 0 ∧ renormalized.right.val ≠ weighted.right.val * q ∧
    renormalized.right.val * diagonal renormalized.σ₂ =
      weighted.right.val * diagonal weighted.σ₂ * q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [renormalized, twice, adjusted]
  · norm_num [renormalized, weighted, adjusted, weights]
  · intro h
    have he := congrFun (congrFun h 0) 0
    norm_num [renormalized, weighted, normalizedRight, q] at he
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [renormalized, weighted, normalizedRight, q, adjusted, weights, Matrix.mul_apply,
        Fin.sum_univ_two, diagonal_apply]

-- A compatible construction with distinct nonunit weights checks both core values, not just
-- diagonality. Using the left factor or the transpose instead of the inverse breaks this case.
example :
    let g := renormalized.toMultiPair
    contract g.row.left₁ (singleMode wtA) g.analysis (fun _ => 0) (fun _ => 0) = 788 / 17 ∧
    contract g.row.left₂ (singleMode wtB) g.analysis (fun _ => 1) (fun _ => 1) = 233 / 17 := by
  obtain ⟨a, b⟩ := renormalized.toMultiPair_cores
  dsimp only
  rw [a, b]
  norm_num [diagonal_apply, renormalized, twice, adjusted]

/-- A multi-index and the index in a preserved matched mode need not be interchangeable. -/
theorem unequal_mode_sizes :
    let D : Array₃ (Fin 3) (Fin 2) (Fin 4) := fun k b c => k.val * 100 + b.val * 10 + c.val
    xMode D (1, 3) 0 = 103 ∧ yMode D (2, 1) 0 = 210 ∧ rowMode D 1 (0, 2) = 102 := by
  norm_num [xMode, yMode, rowMode]

-- Preserving mode zero in a 2-by-3 matched box leaves the 3-coordinate in the row;
-- preserving mode one instead leaves the 2-coordinate. The same column label 1 does
-- not designate the same original entry.
private abbrev shape : Fin 2 → ℕ := ![2, 3]
private def coded : Array₃ (Fin 2) (Fin (shape 0)) (Fin (shape 1)) :=
  fun k x y => (100 * k.val + 10 * x.val + y.val : ℕ)

example :
    columnMode (twoMode (d := shape) coded) 0
      (1, (otherIndex shape 0 1 (by decide)).symm (2 : Fin 3)) (1 : Fin 2) = 112 ∧
    columnMode (twoMode (d := shape) coded) 1
      (1, (otherIndex shape 1 0 (by decide)).symm (0 : Fin 2)) (1 : Fin 3) = 101 := by
  change (((100 * 1 + 10 * 1 + 2 : ℕ) : ℝ) = 112) ∧ (((100 * 1 + 10 * 0 + 1 : ℕ) : ℝ) = 101)
  norm_num

-- Two nontrivial, distinct factors: a nonorthogonal basis in mode zero and a rotation in
-- mode one. Swapping the factors, or using the primal rather than the dual, gives a
-- different entry of the contracted delta array.
private abbrev box : Fin 2 → ℕ := fun _ => 2
private abbrev factors : (i : Fin 2) → Sq := ![rightX.invᵀ, rotationUnit.invᵀ]
private abbrev swapped : (i : Fin 2) → Sq := ![rotationUnit.invᵀ, rightX.invᵀ]
private abbrev primal : (i : Fin 2) → Sq := ![rightX.valᵀ, rotationUnit.valᵀ]

private theorem delta_contract (T : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ) :
    contract (1 : Matrix (Fin 2 → Fin 2) _ ℝ) 1 T = T := by simp [contract]

example :
    let i : Fin 2 → Fin 2 := ![1, 0]
    let j : Fin 2 → Fin 2 := ![0, 1]
    let C (F : Fin 2 → Sq) := contract (1 : Matrix (Fin 2 → Fin 2) _ ℝ) 1 (modeProduct (d := box) F)
    C factors i j = 3 / 5 ∧ C swapped i j = 0 ∧ C primal i j = 12 / 25 := by
  dsimp only
  simp only [delta_contract, modeProduct_two]
  norm_num [factors, swapped, primal, rightX, rotationUnit, rotation, v, w, Matrix.kronecker_apply,
    Matrix.submatrix, piFinTwoEquiv, Function.swap]

private abbrev edge := Fin 2 × Fin 2
private abbrev delta : Array₃ edge (Fin 2) (Fin 2) := identityArray

private def identityRows : Matrix.GSVD (rowMode delta) (rowMode delta) where
  left₁ := 1
  left₂ := 1
  right := 1
  σ₁ := fun _ => 1
  σ₂ := fun _ => 1
  gram₁ := by simp
  gram₂ := by simp
  normalized j := by simp [Matrix.one_apply]
  pos₁ := by simp
  pos₂ := by simp
  decomp₁ := by simp [delta, rowMode_identityArray]
  decomp₂ := by simp [delta, rowMode_identityArray]

-- A genuine third-order factorization with both matched modes of size two: independent
-- orthogonal bases in the matched modes give a nondiagonal core in both APIs.
private def flipX : Sqˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def matchedDelta : Pair delta delta := by
  let hr := identityRows
  let makeMode (D : Matrix (edge × Fin 2) (Fin 2) ℝ) (V : Sqˣ) (hV : V.valᵀ * V.val = 1)
      (hn : ∀ j, ∑ i, V.val i j ^ 2 = 1) (hD : Dᵀ * D = (2 : ℝ) • (1 : Sq)) :
      Matrix.GSVD D D := by
    let U := (Real.sqrt 2)⁻¹ • (D * V.val)
    have hs : 0 < Real.sqrt 2 := by positivity
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hvv : V.val * V.valᵀ = 1 := by
      have h := congrArg (fun Z : Sq => V.val * Z * V.inv) hV
      simpa [Matrix.mul_assoc] using h
    have hu : Uᵀ * U = 1 := by
      dsimp [U]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ D, hD, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, hV, smul_smul, smul_smul]
      have e : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by field_simp; nlinarith
      rw [e, one_smul]
    have hd : D = U * diagonal (fun _ => Real.sqrt 2) * V.valᵀ := by
      have dd : diagonal (fun _ : Fin 2 => Real.sqrt 2) = (Real.sqrt 2) • (1 : Sq) := by
        ext i j; by_cases h : i = j <;> simp [h]
      simp [U, dd, Matrix.mul_smul, smul_smul, hs.ne', Matrix.mul_assoc, hvv]
    exact ⟨U, U, V, _, _, hu, hu, hn, fun _ => hs, fun _ => hs, hd, hd⟩
  obtain ⟨hx,hy⟩ := identityArray_grams (X := Fin 2) (Y := Fin 2)
  refine ⟨hr, makeMode _ flipX ?_ ?_ (by simpa using hx),
    makeMode _ rotationUnit rotationUnit.inv_val rotatedIdentity.normalized (by simpa using hy)⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [flipX, Matrix.mul_apply, Fin.sum_univ_two]
  · intro j; fin_cases j <;> norm_num [flipX, Fin.sum_univ_two]

example :
    let m := Pair.toMultiPair (d := box) matchedDelta
    let i : Fin 2 → Fin 2 := ![1, 0]
    let j : Fin 2 → Fin 2 := ![0, 1]
    contract m.row.left₁ (twoMode delta) m.analysis i j = -(4 / 5) ∧
    contract m.row.left₂ (twoMode delta) m.analysis i j = -(4 / 5) := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := Pair.toMultiPair_cores (d := box) matchedDelta
  rw [h₁, h₂]
  change contract (1 : Matrix edge edge ℝ) 1 (analysisMap flipX rotationUnit) (1, 0) (0, 1) = _ ∧ _
  norm_num [matchedDelta, Pair.core₂, contract, analysisMap, delta, flipX, rotationUnit,
    rotation, rowMode_identityArray, piFinTwoEquiv, Matrix.submatrix, Matrix.kronecker_apply,
    identityRows, Function.swap]

end

end TensorGSVDTest
