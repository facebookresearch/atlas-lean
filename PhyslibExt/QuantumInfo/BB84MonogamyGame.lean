/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Quantum.Wiesner
public import QuantumInfo.Measurements.POVM
import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The BB84 monogamy-of-entanglement game

Two separated players guess a hidden string after its preparation basis is revealed.

## i. Overview

The referee samples independent uniform strings $x,\theta$ and supplies the product state
$H^\theta|x\rangle$ to a channel. The channel splits this input between Bob and Charlie before
learning $\theta$. The players then learn the full basis string, but cannot communicate. Each can
use any POVM on their own **arbitrary finite-dimensional** memory; neither their measurements nor
the channel must factor across the rounds. Both must guess the whole string correctly to win.

## ii. Key results

* `BB84Monogamy.all_strategies_bound` bounds every such channel and pair of local POVM families.
* `BB84Monogamy.breidbart_success` gives the attaining strategy's success on each individual input.
* `BB84Monogamy.parallel_repetition` gives the exact maximum $((1+1/\sqrt2)/2)^n$.

## iii. Table of contents

* A. Block operators for local effects
* B. Product basis overlaps and the row norm bound
* C. From the row bound to the channel's winning probability
* D. Product Breidbart measurement with two classical outputs
* E. Exact value of the prepare-and-split game

## iv. References

M. Tomamichel, S. Fehr, J. Kaniewski and S. Wehner, *A monogamy-of-entanglement game with
applications to device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in arXiv:1210.4359v3, Lemma 2,
pp. 6–7; Definitions 1–3 and Theorem 3, (4)–(6), pp. 7–9; Proposition 6 and its proof, pp. 13–14.
Theorem 3 concerns a referee measuring a shared state. Proposition 6 uses that theorem to bound
a prepare-and-split strategy. Here the exact channel-game maximum is proved directly for every
finite memory size, with an attaining channel even when the referee fixes the preparation.
-/

@[expose] public section

noncomputable section

open Matrix WithLp Finset Complex Cslib.Crypto.Wiesner
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

namespace BB84Monogamy

variable {X Y H B C : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-! ## A. Block operators for local effects -/

/-- Complex matrices between two finite coordinate spaces. -/
private abbrev M (X Y : Type*) :=
  Matrix X Y ℂ

/-- Assemble a matrix from its indexed family of rectangular blocks. -/
private def blk (F : X → Y → M B C) : M (X × B) (Y × C) :=
  .of fun i j ↦ F i.1 j.1 i.2 j.2

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [DecidableEq C] in
private lemma blk_mul {Z D : Type*} (F : X → Y → M B C)
    (G : Y → Z → M C D) : blk F * blk G = blk (fun i j ↦ ∑ k, F i k * G k j) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] in
private lemma blk_star (F : X → Y → M B C) : (blk F)ᴴ = blk (fun i j ↦ (F j i)ᴴ) := by rfl

omit [Fintype X] [Fintype B] in
private lemma blk_one : (blk (fun (i j : X) ↦ if i = j then (1 : M B B) else 0)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change
    (if i = j then (1 : Matrix B B ℂ) else 0) a b =
      (1 : Matrix (X × B) (X × B) ℂ) (i, a) (j, b)
  by_cases hij : i = j
  · subst j; rw [ite_eq_left rfl, Matrix.one_apply, Matrix.one_apply]; simp
  · rw [ite_eq_right hij, Matrix.zero_apply, Matrix.one_apply, ite_eq_right (by simp [hij])]

/-- Place operators on a block diagonal, with zero off-diagonal blocks. -/
private def diagB (F : X → M B B) :=
  blk (fun i j ↦ if i = j then F i else 0)

private lemma diag_norm (F : X → M B B) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i, ‖F i‖ ≤ r) :
    ‖diagB F‖ ≤ r := by
  rw [cstar_norm_def]; apply ContinuousLinearMap.opNorm_le_bound _ hr; intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let w : EuclideanSpace ℂ B := toLp 2 fun a ↦ v (i, a)
  have ha (a : B) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X × B)) (diagB F) v) (i, a) =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := B)) (F i) w) a := by
    change
      (∑ k : X × B, (if i = k.1 then F i else 0) a k.2 * v k) = ∑ k : B, F i a k * v (i, k)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simp_rw [ha]
  change
    (∑ a, ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := B)) (F i) w) a‖ ^ 2) ≤
      r ^ 2 * ∑ a, ‖w a‖ ^ 2
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← mul_pow]; gcongr
  exact
    (Matrix.l2_opNorm_mulVec (F i) w).trans
      (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _))

omit [DecidableEq X] in
private lemma iso_norm (A : M X Y) (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h' := l2_opNorm_conjTranspose_mul_self A; rw [h] at h'
  rcases isEmpty_or_nonempty Y with hY | hY
  · have h0 : A = 0 := Subsingleton.elim _ _; simp [h0]
  · rw [norm_one] at h'; nlinarith [norm_nonneg A]

/-- Positive square root of a local measurement effect. -/
private def root (P : POVM X B) (i : X) :=
  (P.mats i).sqrt.mat

omit [DecidableEq X] in
private lemma rherm (P : POVM X B) (i : X) : (root P i)ᴴ = root P i :=
  (P.mats i).sqrt.property

omit [DecidableEq X] in
private lemma rsum (P : POVM X B) : ∑ i, (root P i)ᴴ * root P i = 1 := by
  have hh (i : X) : (root P i)ᴴ * root P i = (P.mats i).mat := by
    rw [rherm]
    exact HermitianMat.sqrt_sq (P.nonneg i)
  simp_rw [hh]; rw [← HermitianMat.mat_finset_sum, P.normalized]; rfl

/-- Lift Bob's square root to both output registers by adjoining the identity on Charlie. -/
private def bob (P : POVM X B) (x : X) :=
  root P x ⊗ₖ (1 : M C C)

/-- Lift Charlie's square root to both output registers by adjoining the identity on Bob. -/
private def charlie (Q : POVM X C) (x : X) :=
  (1 : M B B) ⊗ₖ root Q x

omit [Fintype C] [DecidableEq X] in
private lemma bherm (P : POVM X B) (x : X) : (bob (C := C) P x)ᴴ = bob P x := by
  simp [bob, conjTranspose_kronecker, rherm]

omit [Fintype B] [DecidableEq X] in
private lemma cherm (Q : POVM X C) (x : X) : (charlie (B := B) Q x)ᴴ = charlie Q x := by
  simp [charlie, conjTranspose_kronecker, rherm]

omit [DecidableEq X] in
private lemma bsum (P : POVM X B) : ∑ x, (bob (C := C) P x)ᴴ * bob P x = 1 := by
  rw [← one_kronecker_one (m := B) (n := C) (α := ℂ), ← rsum P]; ext ⟨b, c⟩ ⟨d, e⟩
  simp [bob, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.sum_apply, ← Finset.sum_mul]

omit [DecidableEq X] in
private lemma csum (Q : POVM X C) : ∑ x, (charlie (B := B) Q x)ᴴ * charlie Q x = 1 := by
  rw [← one_kronecker_one (m := B) (n := C) (α := ℂ), ← rsum Q]; ext ⟨b, c⟩ ⟨d, e⟩
  simp [charlie, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.sum_apply,
    ← Finset.mul_sum]

omit [DecidableEq X] in
private lemma commuteBC (P : POVM X B) (Q : POVM X C) (x y : X) :
    bob P x * charlie Q y = charlie Q y * bob P x := by
  simp [bob, charlie, ← mul_kronecker_mul]

omit [DecidableEq X] in
private lemma individual (A : X → M H H) (hA : ∑ i, (A i)ᴴ * A i = 1) (i : X) : ‖A i‖ ≤ 1 := by
  have h0 (i : X) : 0 ≤ (A i)ᴴ * A i := (posSemidef_conjTranspose_mul_self _).nonneg
  have he := (Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h0 x) (mem_univ i))
  rw [hA] at he
  have hh := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 i)).2 he
  rw [l2_opNorm_conjTranspose_mul_self] at hh; nlinarith [norm_nonneg (A i)]

/-- Attach the first label using a family of Kraus maps, retaining the second label. -/
private def liftL (A : X → M H H) : M ((X × Y) × H) (Y × H) :=
  blk fun ij j ↦ if ij.2 = j then A ij.1 else 0

/-- Attach the second label using a family of Kraus maps, retaining the first label. -/
private def liftR (A : Y → M H H) : M ((X × Y) × H) (X × H) :=
  blk fun ij i ↦ if ij.1 = i then A ij.2 else 0

omit [DecidableEq X] in
private lemma liftL_iso (A : X → M H H) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (liftL (Y := Y) A)ᴴ * liftL (Y := Y) A = 1 := by
  unfold liftL; rw [blk_star, blk_mul, ← blk_one]; congr 1; funext i j
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j <;> simp [hij, apply_ite, ite_mul, hA, eq_comm]

omit [DecidableEq Y] in
private lemma liftR_iso (A : Y → M H H) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (liftR (X := X) A)ᴴ * liftR (X := X) A = 1 := by
  unfold liftR; rw [blk_star, blk_mul, ← blk_one]; congr 1; funext i j
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j <;> simp [hij, apply_ite, ite_mul, Finset.sum_ite_irrel, hA, eq_comm]

/-- Product of the two commuting local square roots for a shared guess. -/
private def winroot (P : POVM X B) (Q : POVM X C) (i : X) : M (B × C) (B × C) :=
  bob P i * charlie Q i

-- Each POVM family lifts isometrically to a distinct label register. The middle diagonal
-- carries the individual input-basis overlaps, and each of the four outer factors contracts.
private lemma overlap_block (P P' : POVM X B) (Q Q' : POVM X C) (c : X → X → ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hc : ∀ i j, ‖c i j‖ ≤ r) :
    ‖blk (fun i j ↦ c i j • (winroot P Q i * (winroot P' Q' j)ᴴ))‖ ≤ r := by
  let D := diagB fun i ↦ charlie (B := B) Q i; let E := diagB fun j ↦ bob (C := C) P' j
  let L := liftL (Y := X) (bob (C := C) P); let R := liftR (X := X) (charlie (B := B) Q')
  let M₀ := diagB fun k : X × X ↦ c k.1 k.2 • (1 : M (B × C) (B × C))
  have hd : ‖D‖ ≤ 1 := diag_norm _ zero_le_one (individual _ (csum Q))
  have he : ‖E‖ ≤ 1 := diag_norm _ zero_le_one (individual _ (bsum P'))
  have hl : ‖L‖ ≤ 1 := iso_norm _ (liftL_iso _ (bsum P))
  have ht : ‖Rᴴ‖ ≤ 1 :=
    (l2_opNorm_conjTranspose R).le.trans (iso_norm _ (liftR_iso _ (csum Q')))
  have hone : ‖(1 : M (B × C) (B × C))‖ ≤ 1 := iso_norm (1 : M (B × C) (B × C)) (by simp)
  have hmid : ‖M₀‖ ≤ r := diag_norm _ hr fun k ↦ by rw [norm_smul]; grw [hone, mul_one, hc]
  have eqn :
    blk (fun i j ↦ c i j • (winroot P Q i * (winroot P' Q' j)ᴴ)) =
      D * (Rᴴ * (M₀ * (L * E))) := by
    dsimp only [D, E, R, M₀, L, diagB, liftR, liftL]
    rw [blk_star, blk_mul, blk_mul, blk_mul, blk_mul]; congr 1; funext i j
    simp only [winroot, conjTranspose_mul, cherm, bherm, eq_comm, apply_ite, conjTranspose_zero,
      ite_mul, zero_mul, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, Algebra.smul_mul_assoc,
      one_mul, Fintype.sum_prod_type, Prod.mk.injEq, sum_ite_irrel, sum_const_zero]
    simp only [ite_and, sum_ite_eq, mem_univ, ↓reduceIte, mul_ite, Algebra.mul_smul_comm,
      mul_zero]
    rw [commuteBC P Q i i]; simp only [mul_assoc]
    rw [← mul_assoc (bob P i), commuteBC P Q' i j, mul_assoc]
  rw [eqn]
  calc
    _ ≤ ‖D‖ * (‖Rᴴ‖ * (‖M₀‖ * (‖L‖ * ‖E‖))) := by
      grw [Matrix.l2_opNorm_mul D _, Matrix.l2_opNorm_mul Rᴴ _, Matrix.l2_opNorm_mul M₀ _,
        Matrix.l2_opNorm_mul L E]
    _ ≤ 1 * (1 * (r * (1 * 1))) := by gcongr
    _ = _ := by ring

/-! ## B. Product basis overlaps and the row norm bound -/

/-- Words of length $n$ in the qubit computational basis. -/
private abbrev Bits (n : ℕ) :=
  Fin n → Qubit

/-- Single-qubit change of basis: identity for zero, Hadamard for one. -/
private def loc (t : Qubit) : Matrix Qubit Qubit ℂ :=
  if t = 0 then 1 else Qubit.H

/-- Real product amplitude of one BB84 word in the computational basis. -/
private def basis {n : ℕ} (t : Bits n) (x a : Bits n) :=
  ∏ i, loc (t i) (a i) (x i)

/-- Overlap magnitude between a computational basis ket and a Hadamard basis ket. -/
private def κ : ℝ :=
  √(1 / 2)

/-- Product overlap bound: each nonzero basis difference costs one factor of $1/\sqrt2$. -/
private def wt {n : ℕ} (k : Bits n) : ℝ :=
  ∏ i, if k i = 0 then 1 else κ

private lemma kpos : 0 ≤ κ :=
  Real.sqrt_nonneg _

private lemma wpos {n : ℕ} (k : Bits n) : 0 ≤ wt k :=
  Finset.prod_nonneg
    (fun i _ ↦ by
      split <;>
        first
        | exact zero_le_one
        | exact kpos)

private lemma loc_bound (t s x y : Qubit) :
    ‖∑ a, loc t a x * star (loc s a y)‖ ≤ if s - t = 0 then 1 else κ := by
  have htwo : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt 2) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  fin_cases t <;> fin_cases s <;> fin_cases x <;> fin_cases y <;>
      norm_num [loc, Qubit.H, Fin.sum_univ_two, Matrix.one_apply, κ, Complex.norm_real,
        Real.sqrt_nonneg, ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt] <;>
    norm_num [abs_of_nonneg (Real.sqrt_nonneg _), ← _root_.mul_inv_rev, htwo]

private lemma basis_bound {n : ℕ} (t s x y : Bits n) :
    ‖∑ a, basis t x a * star (basis s y a)‖ ≤ wt (s - t) := by
  simp only [basis, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ loc (t i) a (x i) * star (loc (s i) a (y i))), norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ loc_bound ..)

private lemma wsum (n : ℕ) : ∑ k : Bits n, wt k = (1 + κ) ^ n := by
  unfold wt
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Qubit) ↦ if a = 0 then (1 : ℝ) else κ)]
  simp [Fin.sum_univ_two]

/-- Shift the block label by an equivalence and leave the inner coordinate unchanged. -/
private def permB (e : X ≃ X) : M (X × H) (X × H) :=
  blk fun i j ↦ if e i = j then 1 else 0

private lemma perm_iso (e : X ≃ X) : (permB (H := H) e)ᴴ * permB (H := H) e = 1 := by
  unfold permB; rw [blk_star, blk_mul, ← blk_one]; congr 1; funext i j
  rw [← Equiv.sum_comp e.symm]; by_cases hij : i = j <;> simp [hij, apply_ite, eq_comm]

/-- Stack row matrices vertically, retaining the basis-choice label as part of the row. -/
private def stack {n : ℕ} (R : Bits n → M H Y) : M (Bits n × H) Y :=
  .of fun i j ↦ R i.1 i.2 j

-- Split the block Gram matrix into translated diagonals indexed by k = s − t. Each
-- translation is an isometry, so the triangle inequality gives precisely the row sum.
private lemma stack_bound {n : ℕ} (R : Bits n → M H Y)
    (h : ∀ t s, ‖R t * (R s)ᴴ‖ ≤ wt (s - t)) : ‖(stack R)ᴴ * stack R‖ ≤ (1 + κ) ^ n := by
  let A := stack R
  let T := fun k : Bits n ↦
    diagB (fun t ↦ R t * (R (t + k))ᴴ) * permB (H := H) (Equiv.addRight k)
  have hh (k : Bits n) : ‖T k‖ ≤ wt k := by
    have hd :=
      diag_norm (fun t ↦ R t * (R (t + k))ᴴ) (wpos k) (fun t ↦ by simpa using h t (t + k))
    have hp := iso_norm _ (perm_iso (H := H) (Equiv.addRight k))
    exact
      (Matrix.l2_opNorm_mul ..).trans
        (by simpa using mul_le_mul hd hp (norm_nonneg _) (wpos k))
  have hk (k : Bits n) : T k = blk (fun t s ↦ if t + k = s then R t * (R (t + k))ᴴ else 0) := by
    dsimp only [T, diagB, permB]; rw [blk_mul]; congr 1; funext t s
    rw [Finset.sum_eq_single t]
    · by_cases ha : t + k = s <;> simp [ha]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have he : A * Aᴴ = ∑ k, T k := by
    ext ⟨t, i⟩ ⟨s, j⟩; simp_rw [hk]; rw [Matrix.sum_apply]
    change (R t * (R s)ᴴ) i j = ∑ k, (if t + k = s then R t * (R (t + k))ᴴ else 0) i j
    rw [Finset.sum_eq_single (s - t)]; · simp
    · intro k _ hk'; have hne : t + k ≠ s := by intro ha; apply hk'; rw [← ha]; abel
      rw [ite_eq_right hne, Matrix.zero_apply]
    · simp
  have h1 := l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h1
  rw [l2_opNorm_conjTranspose_mul_self, ← h1, he]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun k _ ↦ hh k)).trans_eq (wsum n))

/-- Chosen-basis amplitude multiplied by the square roots of both local winning effects. -/
private def testRow {n : ℕ} (P : POVM (Bits n) B) (Q : POVM (Bits n) C) (t : Bits n) :=
  blk fun x a ↦ basis t x a • winroot P Q x

private lemma row_pair {n : ℕ} (P P' : POVM (Bits n) B) (Q Q' : POVM (Bits n) C)
    (t s : Bits n) : ‖testRow P Q t * (testRow P' Q' s)ᴴ‖ ≤ wt (s - t) := by
  unfold testRow; rw [blk_star, blk_mul]
  convert overlap_block P P' Q Q' _ _ (wpos (s - t)) (basis_bound t s) using 2; congr 1
  funext x y
  simp [conjTranspose_smul, smul_smul, ← Finset.sum_smul, mul_comm]

/-! ## C. From the row bound to the channel's winning probability -/

/-- Joint effect of the two local outcomes with the same label. -/
private def eff (P : POVM X B) (Q : POVM X C) (x : X) :=
  (P.mats x).mat ⊗ₖ (Q.mats x).mat

omit [DecidableEq X] in
private lemma joint_sq (P : POVM X B) (Q : POVM X C) (x : X) :
    (winroot P Q x)ᴴ * winroot P Q x = eff P Q x := by
  simp only [winroot, bob, charlie, ← mul_kronecker_mul, one_mul, mul_one,
    conjTranspose_kronecker, rherm]
  simp only [root, HermitianMat.sqrt_sq (P.nonneg x), HermitianMat.sqrt_sq (Q.nonneg x), eff]

private lemma note_eq {n : ℕ} (t x i j : Bits n) :
    (noteState x t).m i j = basis t x i * star (basis t x j) := by
  rw [noteState_apply]
  simp [basis, loc, star_prod, Finset.prod_mul_distrib]

private lemma row_gram {n : ℕ} (t : Bits n) (P : POVM (Bits n) B) (Q : POVM (Bits n) C)
    (i j : Bits n) (b d : B × C) :
    ((testRow P Q t)ᴴ * testRow P Q t) (i, b) (j, d) =
      ∑ x, (noteState x t).m j i * eff P Q x b d := by
  unfold testRow; rw [blk_star, blk_mul]
  change (∑ x, (basis t x i • winroot P Q x)ᴴ * (basis t x j • winroot P Q x)) b d = _
  simp only [Matrix.sum_apply, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    joint_sq, note_eq, Matrix.smul_apply, smul_eq_mul]

/-- Unnormalized Choi matrix reordered to put the input register first. -/
private def swappedJ {D : Type*} [Fintype D] [DecidableEq D] (Φ : CPTPMap D H) :
    M (D × H) (D × H) :=
  Φ.choi.submatrix Prod.swap Prod.swap

private lemma reorder {A H X : Type*} [Fintype A] [Fintype H] [Fintype X]
    (f : A → H → A → H → X → ℂ) :
    (∑ i, ∑ b, ∑ j, ∑ d, ∑ x, f i b j d x) = ∑ x, ∑ b, ∑ d, ∑ i, ∑ j, f i b j d x := by
  conv_lhs => enter [2, i, 2, b, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; congr 1; funext x
  rw [Finset.sum_comm]; congr 1; funext b
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

-- Swapping the two Choi indices puts the referee register first. Contracting against
-- the Gram matrix then gives the Born scores of the actual prepared input states.
private lemma tr_score {n : ℕ} (t : Bits n) (Φ : CPTPMap (Bits n) (B × C))
    (P : POVM (Bits n) B) (Q : POVM (Bits n) C) :
    (swappedJ Φ * ((testRow P Q t)ᴴ * testRow P Q t)).trace =
      ∑ x, ((Φ.map (noteState x t).m) * eff P Q x).trace := by
  have hm (x : Bits n) (b d : B × C) :
    Φ.map (noteState x t).m b d = ∑ i, ∑ j, (noteState x t).m i j * Φ.choi (b, i) (d, j) := by
    conv_lhs => rw [← MatrixMap.choi_map_inv Φ.map]
    rfl
  change
    (∑ a : Bits n × (B × C),
        ∑ e : Bits n × (B × C), (swappedJ Φ) a e * ((testRow P Q t)ᴴ * testRow P Q t) e a) =
      ∑ x, ∑ b : B × C, ∑ d : B × C, Φ.map (noteState x t).m b d * eff P Q x d b
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun e : Bits n × (B × C) ↦ _)]
  simp only [swappedJ, submatrix_apply, Prod.swap_prod_mk, row_gram, hm, Finset.mul_sum,
    Finset.sum_mul]
  exact
    reorder
        (fun i b j d x ↦
          Φ.choi (b, i) (d, j) * ((noteState x t).m i j * eff P Q x d b)) |>.trans
      (by simp only [mul_left_comm, mul_assoc])

omit [Fintype Y] [DecidableEq Y] [DecidableEq H] in
private lemma stack_sq {n : ℕ} (R : Bits n → M H Y) :
    (stack R)ᴴ * stack R = ∑ t, (R t)ᴴ * R t := by
  ext i j
  simp [stack, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private lemma pdtrace {D : Type*} [Fintype D] [DecidableEq D] (Φ : CPTPMap D H)
    (A : M (D × H) (D × H)) (hp : 0 ≤ A) (r : ℝ) (hr : 0 ≤ r) (hb : ‖A‖ ≤ r) :
    ((swappedJ Φ * A).trace).re ≤ (Fintype.card D : ℝ) * r := by
  let J : HermitianMat (D × H) ℂ := ⟨swappedJ Φ, (Φ.choi_PSD_of_CPTP.submatrix Prod.swap).1⟩
  let V : HermitianMat (D × H) ℂ := ⟨A, (Matrix.nonneg_iff_posSemidef.mp hp).1⟩
  have hj : 0 ≤ J := HermitianMat.zero_le_iff.mpr (Φ.choi_PSD_of_CPTP.submatrix Prod.swap)
  have hv : V ≤ r • (1 : HermitianMat (D × H) ℂ) := by
    have h := (CStarAlgebra.norm_le_iff_le_algebraMap A hr hp).mp hb
    rw [Algebra.algebraMap_eq_smul_one] at h; exact h
  have hh := HermitianMat.inner_mono hj hv
  have ht : J.trace = (Fintype.card D : ℝ) := by
    change ((swappedJ Φ).trace).re = _
    have tr : (swappedJ Φ).trace = Φ.choi.trace :=
      Equiv.sum_comp (Equiv.prodComm D H) (fun z ↦ Φ.choi z z)
    rw [tr, Φ.Tr_of_choi_of_CPTP]; simp
  rw [HermitianMat.inner_smul_right, HermitianMat.inner_one, ht,
    HermitianMat.inner_eq_re_trace] at hh
  exact hh.trans_eq (mul_comm ..)

/-- Uniformly averaged joint Born probability for the prepared BB84 states. -/
private def score {n : ℕ} (Φ : CPTPMap (Bits n) (B × C)) (P : Bits n → POVM (Bits n) B)
    (Q : Bits n → POVM (Bits n) C) :=
  (∑ t, ∑ x, (((Φ.map (noteState x t).m) * eff (P t) (Q t) x).trace).re) / ((2 : ℝ) ^ n) ^ 2

private lemma upper {n : ℕ} (Φ : CPTPMap (Bits n) (B × C)) (P : Bits n → POVM (Bits n) B)
    (Q : Bits n → POVM (Bits n) C) : score Φ P Q ≤ ((1 + κ) / 2) ^ n := by
  let R := fun t ↦ testRow (P t) (Q t) t
  have hb := stack_bound R (fun t s ↦ row_pair ..)
  have hu :=
    pdtrace Φ _ (Matrix.posSemidef_conjTranspose_mul_self (stack R)).nonneg _
      (pow_nonneg (by linarith [kpos]) n) hb
  rw [stack_sq, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum] at hu
  simp only [R, tr_score, Complex.re_sum] at hu
  have card : Fintype.card (Bits n) = 2 ^ n := by simp [Bits, Qubit, Fintype.card_pi]
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at hu; unfold score; rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2 : ℝ) ^ n)]

/-! ## D. Product Breidbart measurement with two classical outputs -/

/-- Cosine component of the first row of the Breidbart basis. -/
private def a : ℝ :=
  Real.cos (Real.pi / 8)

/-- Sine component of the first row of the Breidbart basis. -/
private def b : ℝ :=
  Real.sin (Real.pi / 8)

/-- Real two-row Breidbart measurement basis in computational coordinates. -/
private def rot : M Qubit Qubit :=
  !![↑a, ↑b; -↑b, ↑a]

/-- Product measurement amplitude in the Breidbart basis. -/
private def br {n : ℕ} (z i : Bits n) : ℂ :=
  ∏ l, rot (z l) (i l)

private lemma rot_orth (i j : Qubit) :
    ∑ z, star (rot z i) * rot z j = if i = j then 1 else 0 := by
  have h : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  fin_cases i <;> fin_cases j <;> norm_num [rot, Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;>
    first
    | exact h
    | exact (add_comm ..).trans h

private lemma br_orth {n : ℕ} (i j : Bits n) :
    ∑ z, star (br z i) * br z j = if i = j then 1 else 0 := by
  simp only [br, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l z ↦ star (rot z (i l)) * rot z (j l))]; simp only [rot_orth]
  by_cases h : i = j; · subst j; simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp h; rw [ite_eq_right h]
    exact Finset.prod_eq_zero (mem_univ l) (by simp [hl])

/-- Kraus map for outcome $z$: place its amplitude at the single output word pair $(z,z)$. -/
private def cpK {n : ℕ} (z : Bits n) : M (Bits n × Bits n) (Bits n) :=
  .of fun u i ↦ if u = (z, z) then br z i else 0

private lemma cp_norm {n : ℕ} : ∑ z : Bits n, (cpK z)ᴴ * cpK z = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, cpK, conjTranspose_apply, Matrix.of_apply, apply_ite,
    star_zero, ite_mul, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  exact br_orth ..

/-- CPTP map obtained by measuring the product Breidbart basis and copying the classical label. -/
private def clChan (n : ℕ) : CPTPMap (Bits n) (Bits n × Bits n) where
  toLinearMap := MatrixMap.of_kraus cpK cpK
  cp := MatrixMap.of_kraus_CP _
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ cp_norm

/-- Computational-basis word POVM on one of the two output memories. -/
private def readBit (n : ℕ) : POVM (Bits n) (Bits n) where
  mats x := HermitianMat.diagonal ℂ (fun i ↦ if i = x then 1 else 0)
  nonneg x := HermitianMat.diagonal_nonneg.mpr (fun i ↦ by split <;> norm_num)
  normalized := by
    ext1; rw [HermitianMat.mat_finset_sum]; ext i j
    by_cases h : i = j <;> simp [HermitianMat.diagonal, h]

private lemma rd {n : ℕ} (x : Bits n) (v u : Bits n × Bits n) :
    eff (readBit n) (readBit n) x v u = if v = (x, x) ∧ u = (x, x) then 1 else 0 := by
  rcases u with ⟨i, j⟩; rcases v with ⟨k, l⟩
  simp [eff, readBit, HermitianMat.diagonal, diagonal_apply]; split_ifs <;> simp_all

private lemma loc_hit (t x : Qubit) : ‖∑ i, rot x i * loc t i x‖ ^ 2 = (1 + κ) / 2 := by
  have hκ : κ = √2 / 2 := by
    unfold κ; rw [Real.sqrt_div (by norm_num)]; rw [Real.sqrt_one]
    field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : a * (√2 / 2) + b * (√2 / 2) = a := by
    have h := Real.cos_sub (Real.pi / 4) (Real.pi / 8)
    rw [show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    dsimp [a, b]; linarith
  have ha : a ^ 2 = (1 + κ) / 2 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h; rw [hκ]
    dsimp [a]; linarith
  have hc : (a : ℂ) * (κ : ℂ) + (b : ℂ) * (κ : ℂ) = (a : ℂ) := by
    exact_mod_cast (show a * κ + b * κ = a by rwa [hκ])
  have hcn : -(b : ℂ) * (κ : ℂ) + (a : ℂ) * (-(κ : ℂ)) = -(a : ℂ) := by linear_combination -hc
  have hinv : ((↑(Real.sqrt 2) : ℂ)⁻¹) = (κ : ℂ) := by unfold κ; norm_num
  fin_cases t <;> fin_cases x <;>
    norm_num [loc, rot, Fin.sum_univ_two, Qubit.H, Matrix.one_apply, Complex.norm_real,
      sq_abs, ha, hinv, hc]
  rw [show -(↑b * (κ : ℂ)) + -(↑a * (κ : ℂ)) = -(a : ℂ) by linear_combination -hc]
  simpa [Complex.norm_real] using ha

private lemma hit {n : ℕ} (t x : Bits n) :
    ‖∑ i, br x i * basis t x i‖ ^ 2 = ((1 + κ) / 2) ^ n := by
  simp only [br, basis, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k i ↦ rot (x k) i * loc (t k) i (x k)), norm_prod, ←
    Finset.prod_pow]
  simp only [loc_hit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma cl_diag {n : ℕ} (x : Bits n) (Z : M (Bits n) (Bits n)) :
    (clChan n).map Z (x, x) (x, x) = ∑ i, ∑ j, br x i * Z i j * star (br x j) := by
  change (MatrixMap.of_kraus cpK cpK Z) (x, x) (x, x) = _
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, cpK, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]; rw [Finset.sum_comm]; congr 1; funext i; rw [Finset.sum_mul]
  · intro j _ h; simp [Ne.symm h]
  · simp

private lemma exactHit {n : ℕ} (t x : Bits n) :
    ((((clChan n).map (noteState x t).m) * eff (readBit n) (readBit n) x).trace).re =
      ((1 + κ) / 2) ^ n := by
  have diag (Z : M (Bits n × Bits n) (Bits n × Bits n)) :
    (Z * eff (readBit n) (readBit n) x).trace = Z (x, x) (x, x) := by
    change (∑ u, ∑ v, Z u v * eff (readBit n) (readBit n) x v u) = _
    simp [rd, ite_and, mul_ite]
  rw [diag, cl_diag, ← hit t x, ← Complex.normSq_eq_norm_sq]
  change _ = ((Complex.normSq (∑ i, br x i * basis t x i) : ℂ)).re
  rw [Complex.normSq_eq_conj_mul_self]; apply congrArg Complex.re
  simp only [map_sum, map_mul, note_eq, Finset.mul_sum, Finset.sum_mul]; congr 1; funext i
  congr 1; funext j; simp only [Complex.star_def]; ring

private lemma exactScore (n : ℕ) :
    score (clChan n) (fun _ ↦ readBit n) (fun _ ↦ readBit n) = ((1 + κ) / 2) ^ n := by
  simp [score, exactHit, Bits, Qubit, Fintype.card_pi]; field_simp


/-! ## E. Exact value of the prepare-and-split game -/

/-- **Joint win probability.** For independent uniform preparation and basis strings, apply
one joint channel to the BB84 product state, then use two separate POVMs chosen using the
revealed basis string. The summand is the Born weight that both outcomes equal $x$, not the
probability that either player is right. Both memories have arbitrary finite dimension.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, Proposition 6 and proof, pp. 13–14](https://arxiv.org/pdf/1210.4359v3#page=13).
The channel-game probability for two local POVMs is defined here. -/
def winProbability {n : ℕ} (Φ : CPTPMap (Fin n → Qubit) (B × C))
    (P : (Fin n → Qubit) → POVM (Fin n → Qubit) B)
    (Q : (Fin n → Qubit) → POVM (Fin n → Qubit) C) : ℝ :=
  (∑ t, ∑ x, ((Φ.map (noteState x t).m *
    ((P t).mats x).mat.kronecker ((Q t).mats x).mat).trace).re) / ((2 : ℝ)^n)^2

/-- **Upper bound for arbitrary finite-dimensional strategies.** In the $n$-qubit prepare-and-split
game, a joint channel is fixed before the basis string is revealed. The two local measurements
can each depend on the full basis string; they need not be projective or independent across
rounds. Their probability of both guessing all bits is at most $((1+1/\sqrt2)/2)^n$.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, Theorem 3, (6), pp. 8–9](https://arxiv.org/pdf/1210.4359v3#page=8), and
Proposition 6, pp. 13–14. The authors give the value for the shared-state game and use it to
bound the prepare-and-split game. -/
theorem all_strategies_bound {n : ℕ} (Φ : CPTPMap (Fin n → Qubit) (B × C))
    (P : (Fin n → Qubit) → POVM (Fin n → Qubit) B)
    (Q : (Fin n → Qubit) → POVM (Fin n → Qubit) C) :
    winProbability Φ P Q ≤ ((1 + 1 / √2) / 2)^n := by
  rw [show 1 / √2 = κ by simp [κ]]; exact upper Φ P Q

/-- **Breidbart splitting channel.** Measure the tensor-product basis given by the orthonormal
single-qubit rows $(\cos(\pi/8),\sin(\pi/8))$ and $(-\sin(\pi/8),\cos(\pi/8))$. On outcome $z$
output the classical pair $|z,z\rangle$. The same classical word can be read separately in both
registers; no quantum state is copied.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, proof of Theorem 3, p. 8](https://arxiv.org/pdf/1210.4359v3#page=8).
Their attaining shared-state strategy prepares the intermediate-basis state and always guesses
zero. The measurement-and-classical-copy channel for the prepare-and-split game is defined here. -/
def breidbartChannel (n : ℕ) : CPTPMap (Fin n → Qubit) ((Fin n → Qubit) × (Fin n → Qubit)) :=
  let K (z : Fin n → Qubit) : Matrix ((Fin n → Qubit) × (Fin n → Qubit)) (Fin n → Qubit) ℂ :=
    .of fun u i ↦ if u = (z,z) then ∏ l,
      (!![(Real.cos (Real.pi/8) : ℂ), (Real.sin (Real.pi/8) : ℂ);
        -(Real.sin (Real.pi/8) : ℂ), (Real.cos (Real.pi/8) : ℂ)] : Matrix Qubit Qubit ℂ)
          (z l) (i l) else 0
  { toLinearMap := MatrixMap.of_kraus K K
    cp := MatrixMap.of_kraus_CP K
    TP := by exact MatrixMap.IsTracePreserving.of_kraus_isTracePreserving K K cp_norm }

/-- **Classical word readout.** Measure a memory in the computational basis and report the
observed word. Applied to the classical output of `breidbartChannel`, this reads the guess.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, Definition 3, p. 8](https://arxiv.org/pdf/1210.4359v3#page=8).
This particular local readout is defined here. -/
def classicalReadout (n : ℕ) : POVM (Fin n → Qubit) (Fin n → Qubit) where
  mats x := HermitianMat.diagonal ℂ (fun i ↦ if i = x then 1 else 0)
  nonneg := by exact (readBit n).nonneg
  normalized := by exact (readBit n).normalized

/-- **Pointwise attainment.** For every single pair of strings $x,\theta$ the Breidbart
splitting channel followed by local classical readout gives the joint correct answer with
probability $((1+1/\sqrt2)/2)^n$. No averaging over the preparation is needed for this equality.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, Theorem 3 and its proof, p. 8](https://arxiv.org/pdf/1210.4359v3#page=8).
Pointwise attainment for the prepare-and-split channel is proved here. -/
theorem breidbart_success {n : ℕ} (x t : Fin n → Qubit) :
    (((breidbartChannel n).map (noteState x t).m *
      (((classicalReadout n).mats x).mat ⊗ₖ ((classicalReadout n).mats x).mat)).trace).re =
      ((1 + 1 / √2) / 2)^n := by
  rw [show 1 / √2 = κ by simp [κ]]; exact exactHit t x

/-- **Exact value of parallel BB84 monogamy in the prepare-and-split game.** A referee
chooses $x,\theta$ independently and uniformly, and supplies $H^\theta|x\rangle$ to an arbitrary
channel. After that channel sends separate finite-dimensional memories to two players, each
learns the basis string $\theta$, and both must guess $x$ without communication. The greatest
winning probability, over every finite memory size, all channels and all local POVMs, is
$((1+1/\sqrt2)/2)^n$. Repeating the one-qubit Breidbart strategy attains it. The empty game
has value one.

Source: M. Tomamichel et al., *A monogamy-of-entanglement game with applications to
device-independent quantum cryptography*, New J. Phys. 15 (2013), 103002,
[DOI](https://doi.org/10.1088/1367-2630/15/10/103002), read in
[arXiv:1210.4359v3, Theorem 3, (6), pp. 8–9](https://arxiv.org/pdf/1210.4359v3#page=8), and
Proposition 6 and its proof, pp. 13–14. Theorem 3 gives the shared-state game value for $n\ge1$;
Proposition 6 applies its upper bound to a splitting attack, and footnote 8, p. 14, states
that this restriction does not change the optimal value. The attaining Breidbart channel and the
empty game are proved here. -/
theorem parallel_repetition (n : ℕ) :
    IsGreatest {p : ℝ | ∃ (B C : Type) (fB : Fintype B) (fC : Fintype C)
      (dB : DecidableEq B) (dC : DecidableEq C),
      letI := fB; letI := fC; letI := dB; letI := dC
      ∃ (Φ : CPTPMap (Fin n → Qubit) (B × C)) (P : (Fin n → Qubit) → POVM (Fin n → Qubit) B)
        (Q : (Fin n → Qubit) → POVM (Fin n → Qubit) C), winProbability Φ P Q = p}
      (((1 + 1 / √2) / 2)^n) := by
  constructor
  · refine ⟨Bits n, Bits n, inferInstance, inferInstance, inferInstance, inferInstance,
      breidbartChannel n, fun _ ↦ classicalReadout n, fun _ ↦ classicalReadout n, ?_⟩
    rw [show 1 / √2 = κ by simp [κ]]; exact exactScore n
  · rintro _ ⟨B, C, fB, fC, dB, dC, Φ, P, Q, rfl⟩
    exact all_strategies_bound Φ P Q

end BB84Monogamy
