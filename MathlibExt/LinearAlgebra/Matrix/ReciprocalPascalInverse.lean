/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Combinatorics.VonSzilySuperCatalan

/-!
# An integer inverse for the reciprocal Pascal matrix

Diagonal scaling turns the reciprocal Pascal matrix into a super Catalan matrix. Pairing
opposite terms in von Szily's identity factors this matrix through an integer unit lower
triangular matrix and a signed diagonal. Parity of the central binomial coefficients clears
the denominators introduced by inverting that diagonal, including in the first column.
-/

open Matrix Finset

namespace Matrix

/-- **The reciprocal Pascal matrix.**

The entry at zero-based row $i$ and column $j$ is the rational reciprocal of
$\binom{i+j}{i}$. This is an entrywise reciprocal, not a matrix inverse.

Source: T. M. Richardson, *The Reciprocal Pascal Matrix*,
[arXiv:1405.6315v1, Definition 1.1, p. 1](https://arxiv.org/pdf/1405.6315v1#page=1). -/
@[expose] public def reciprocalPascal (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j ↦ (((i.val + j.val).choose i.val : ℕ) : ℚ)⁻¹

/-- **An explicit integer inverse for the reciprocal Pascal matrix.**

Set $L_{ik}=\binom{2i}{i+k}$, $G_{ii}=\binom{2i}{i}$ with $G$ diagonal, and
$H=\operatorname{adj}(L)G$. Leave row zero of $H$ unchanged, and multiply each positive row
$k$ by $(-1)^k/2$ to obtain $W$. The inverse is $H^T W$; the divisions by two are exact.

Source: T. M. Richardson, *The Reciprocal Pascal Matrix*,
[arXiv:1405.6315v1](https://arxiv.org/pdf/1405.6315v1#page=2), (10), p. 2, gives the
factorization $G(L^T)^{-1}D^{-1}L^{-1}G$ with $D_{00}=1$ and $D_{kk}=2(-1)^k$ for $k>0$.
The adjugate and integer row-division form is defined here,
and the exactness of its divisions by two is proved here. -/
@[expose] public noncomputable def reciprocalPascalInv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  let L : Matrix (Fin n) (Fin n) ℤ := fun i k ↦ (2 * i.val).choose (i.val + k.val)
  let G : Matrix (Fin n) (Fin n) ℤ := diagonal fun i ↦ ((2 * i.val).choose i.val : ℤ)
  let H := L.adjugate * G
  let W : Matrix (Fin n) (Fin n) ℤ := fun k j ↦
    if k.val = 0 then H k j else (-1) ^ k.val * (H k j / 2)
  Hᵀ * W

namespace ReciprocalPascal

private abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
private abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private def ℓ (i k : ℕ) : ℤ := (2 * i).choose (i + k)
private def g (i : ℕ) : ℤ := (2 * i).choose i
private def d (k : ℕ) : ℤ := if k = 0 then 1 else 2 * (-1) ^ k
private def L (n : ℕ) : ZMat n := fun i k ↦ ℓ i.val k.val
private def G (n : ℕ) : ZMat n := diagonal fun i ↦ g i.val
private def D (n : ℕ) : ZMat n := diagonal fun k ↦ d k.val
private def S (i j : ℕ) : ℕ := (2 * i).factorial * (2 * j).factorial /
  (i.factorial * j.factorial * (i + j).factorial)
private noncomputable def H (n : ℕ) : ZMat n := (L n).adjugate * G n
private noncomputable def W (n : ℕ) : ZMat n := fun k j ↦ if k.val = 0 then H n k j
  else (-1) ^ k.val * (H n k j / 2)
private noncomputable def B (n : ℕ) : ZMat n := (H n)ᵀ * W n
private def q {n : ℕ} (A : ZMat n) : QMat n := A.map (Int.castRingHom ℚ)

/- The factorial quotient defining the super Catalan number is exact. -/
private theorem super_dvd (i j : ℕ) :
    i.factorial * j.factorial * (i + j).factorial ∣ (2 * i).factorial * (2 * j).factorial := by
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  -- Use the same upper bound in all five instances of Legendre's formula.
  have legendre (n : ℕ) (hn : n ≤ 2 * (i + j)) : n.factorial.factorization p =
      ∑ k ∈ Finset.Ico 1 (2 * (i + j) + 1), n / p ^ k :=
    Nat.factorization_factorial hp ((Nat.log_le_self p n).trans_lt (by omega))
  rw [legendre i (by omega), legendre j (by omega), legendre (i + j) (by omega),
    legendre (2 * i) (by omega), legendre (2 * j) (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  -- If adding the residues produces a carry, doubling at least one of them does too.
  simp only [two_mul, Nat.add_div (pow_pos hp.pos k)]
  split_ifs <;> omega

private def signedTerm (i j : ℕ) (k : ℤ) : ℤ :=
  (-1 : ℤ) ^ k.natAbs * ((2 * i).choose ((i : ℤ) + k).toNat : ℤ) *
    ((2 * j).choose ((j : ℤ) + k).toNat : ℤ)

private lemma signedTerm_natCast (i j k : ℕ) :
    signedTerm i j k = (-1 : ℤ) ^ k * ℓ i k * ℓ j k := by
  have h (a : ℕ) : ((a : ℤ) + (k : ℤ)).toNat = a + k := by omega
  simp [signedTerm, ℓ, h]

private lemma signedTerm_neg_natCast {i j k : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    signedTerm i j (-(k : ℤ)) = (-1 : ℤ) ^ k * ℓ i k * ℓ j k := by
  have h (a : ℕ) (ha : k ≤ a) :
      ((2 * a).choose ((a : ℤ) + -(k : ℤ)).toNat : ℤ) = ℓ a k := by
    rw [show ((a : ℤ) + -(k : ℤ)).toNat = 2 * a - (a + k) by omega,
      Nat.choose_symm (show a + k ≤ 2 * a by omega)]
    rfl
  simp only [signedTerm, Int.natAbs_neg, Int.natAbs_natCast, h i hi, h j hj]

/- The center contributes once; each pair of opposite nonzero indices contributes twice. -/
private lemma fold_radius (i j r : ℕ) (hi : r ≤ i) (hj : r ≤ j) :
    ∑ k ∈ Icc (-(r : ℤ)) (r : ℤ), signedTerm i j k =
      ∑ k ∈ range (r + 1), ℓ i k * d k * ℓ j k := by
  induction r with
  | zero => simp [signedTerm, ℓ, d]
  | succ r ih =>
    rw [Nat.cast_succ, sum_Icc_succ_eq_add_endpoints, ← Nat.cast_succ,
      signedTerm_natCast, signedTerm_neg_natCast hi hj, ih (by omega) (by omega),
      sum_range_succ _ (r + 1)]
    rw [show d (r + 1) = 2 * (-1 : ℤ) ^ (r + 1) by simp [d]]
    simp only [Nat.succ_eq_add_one]
    ring

/- Von Szily's identity with opposite indices paired and zero terms padded out to `Fin n`. -/
private theorem super_fold {n : ℕ} (i j : Fin n) :
    (S i.val j.val : ℤ) = ∑ k : Fin n, ℓ i.val k.val * d k.val * ℓ j.val k.val := by
  let r := min i.val j.val
  have hi : r ≤ i.val := min_le_left ..
  have hj : r ≤ j.val := min_le_right ..
  have hlo : max (-(i.val : ℤ)) (-(j.val : ℤ)) = -(r : ℤ) := by dsimp [r]; omega
  have hhi : min (i.val : ℤ) (j.val : ℤ) = (r : ℤ) := by dsimp [r]; omega
  calc
    (S i.val j.val : ℤ) = ∑ k ∈ Icc (-(r : ℤ)) (r : ℤ), signedTerm i.val j.val k := by
      simpa only [S, signedTerm, hlo, hhi] using
        MetaMathlibExt.von_szily_super_catalan_identity i.val j.val
    _ = ∑ k ∈ range (r + 1), ℓ i.val k * d k * ℓ j.val k := fold_radius _ _ _ hi hj
    _ = ∑ k ∈ range n, ℓ i.val k * d k * ℓ j.val k := by
      apply sum_subset (range_mono (show r + 1 ≤ n by omega))
      intro k _ hk
      simp only [mem_range, r] at hk
      have hk' : i.val < k ∨ j.val < k := by omega
      have hzero (a : ℕ) (ha : a < k) : ℓ a k = 0 := by
        simp [ℓ, Nat.choose_eq_zero_of_lt (show 2 * a < a + k by omega)]
      rcases hk' with h | h <;> simp [hzero _ h]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k ↦ ℓ i.val k * d k * ℓ j.val k) n).symm

/- The integer convolution for `S` factors the diagonally scaled reciprocal Pascal matrix. -/
private theorem factor_scaled {n : ℕ}
    (hdiv : ∀ i j : ℕ, i.factorial * j.factorial * (i + j).factorial ∣
      (2 * i).factorial * (2 * j).factorial)
    (hfold : ∀ i j : Fin n, (S i.val j.val : ℤ) =
      ∑ k : Fin n, ℓ i.val k.val * d k.val * ℓ j.val k.val) :
    q (G n) * reciprocalPascal n * q (G n) = q (L n) * q (D n) * (q (L n))ᵀ := by
  have scale (i j : ℕ) : (g i : ℚ) * ((i + j).choose i : ℚ)⁻¹ * (g j : ℚ) = S i j := by
    rw [S, Nat.cast_div (hdiv i j) (by positivity)]
    simp only [g, Int.cast_natCast, two_mul, Nat.cast_add_choose, Nat.cast_mul]
    have hn (k : ℕ) : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hn]
  ext i j
  simp only [q, G, D, diagonal_map (map_zero (Int.castRingHom ℚ)), mul_diagonal, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Matrix.map_apply, Int.coe_castRingHom, L,
    reciprocalPascal]
  rw [scale]
  exact_mod_cast hfold i j

private theorem lower_det (n : ℕ) : (L n).det = 1 := by
  have htri : (L n).IsLowerTriangular := by
    intro i k hik
    have hlt : i.val < k.val := hik
    simp [L, ℓ, Nat.choose_eq_zero_of_lt (show 2 * i.val < i.val + k.val by omega)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [L, ℓ, two_mul]

private theorem scale_unit (n : ℕ) : IsUnit (q (G n)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h : q (G n) = diagonal (fun i : Fin n ↦ (g i.val : ℚ)) := by
    ext i j
    by_cases hij : i = j <;> simp [q, G, hij]
  rw [h, Matrix.det_diagonal, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hp := Nat.choose_pos (show i.val ≤ 2 * i.val by omega)
  simp [g, hp.ne']

private theorem two_dvd_g {i : ℕ} (hi : i ≠ 0) : (2 : ℤ) ∣ g i := by
  change (2 : ℤ) ∣ (i.centralBinom : ℤ)
  exact_mod_cast Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero hi)

/- Every entry below row zero of `adjugate L * G` is even. -/
private theorem H_even {n : ℕ} (hL : (L n).adjugate * L n = 1) (k j : Fin n) (hk : k.val ≠ 0) :
    (2 : ℤ) ∣ H n k j := by
  rw [H, G, mul_diagonal]
  by_cases hj : j.val = 0
  · -- In column zero of `L` the entries are precisely the diagonal entries of `G`.
    let f (i : Fin n) := (L n).adjugate k i * g i.val
    have hkj : k ≠ j := fun h ↦ hk ((congrArg Fin.val h).trans hj)
    have hsum : ∑ i, f i = 0 := calc
      ∑ i, f i = ((L n).adjugate * L n) k j := by
        rw [Matrix.mul_apply]
        simp [f, L, ℓ, g, hj]
      _ = 0 := by rw [hL, one_apply_ne hkj]
    have hrest : (2 : ℤ) ∣ ∑ i ∈ univ.erase j, f i := by
      apply dvd_sum
      intro i hi
      have hij := ne_of_mem_erase hi
      exact dvd_mul_of_dvd_right (two_dvd_g (fun h ↦ hij (Fin.ext (h.trans hj.symm)))) _
    have hsplit := sum_erase_add (s := univ) f (mem_univ j)
    change (2 : ℤ) ∣ f j
    omega
  · exact dvd_mul_of_dvd_right (two_dvd_g hj) _

/- The even entries allow division by the signed diagonal of `D` over the integers. -/
private theorem D_mul_W {n : ℕ} (hL : (L n).adjugate * L n = 1) : D n * W n = H n := by
  ext k j
  simp only [D, diagonal_mul, d, W]
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hs : (-1 : ℤ) ^ k.val * (-1) ^ k.val = 1 := by rw [← mul_pow]; simp
    rw [mul_assoc, ← mul_assoc ((-1 : ℤ) ^ k.val), hs, one_mul]
    have he := H_even hL k j hk
    omega

/- The integral factor gives both inverse identities after casting. -/
private theorem inverse_products {n : ℕ}
    (hfac : q (G n) * reciprocalPascal n * q (G n) = q (L n) * q (D n) * (q (L n))ᵀ)
    (hl : L n * (L n).adjugate = 1) (hp : D n * W n = H n)
    (hg : IsUnit (q (G n))) :
    reciprocalPascal n * q (B n) = 1 ∧ q (B n) * reciprocalPascal n = 1 := by
  have qm (A C : ZMat n) : q (A * C) = q A * q C :=
    (Int.castRingHom ℚ).mapMatrix.map_mul A C
  have hB : B n = G n * (((L n).adjugate)ᵀ * W n) := by
    rw [B, H, transpose_mul, show (G n)ᵀ = G n from diagonal_transpose _, mul_assoc]
  have hLt : (L n)ᵀ * ((L n).adjugate)ᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.mp hl, transpose_one]
  have hreduce : (L n * D n * (L n)ᵀ) * (((L n).adjugate)ᵀ * W n) = G n := calc
    _ = (L n * D n) * (((L n)ᵀ * ((L n).adjugate)ᵀ) * W n) := by simp only [mul_assoc]
    _ = L n * H n := by rw [hLt, one_mul, mul_assoc, hp]
    _ = G n := by rw [H, ← mul_assoc, hl, one_mul]
  have hfac' : q (G n) * reciprocalPascal n * q (G n) = q (L n * D n * (L n)ᵀ) := by
    rw [qm, qm]
    exact hfac
  have hright : reciprocalPascal n * q (B n) = 1 := by
    apply hg.mul_left_cancel
    calc
      _ = (q (G n) * reciprocalPascal n * q (G n)) * q (((L n).adjugate)ᵀ * W n) := by
        rw [hB, qm]
        simp only [mul_assoc]
      _ = q (G n) * 1 := by rw [hfac', ← qm, hreduce, mul_one]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩

/-- **The reciprocal Pascal matrix has an integer two-sided inverse.**

For a positive matrix size $n$, let $R$ be the entrywise reciprocal of the symmetric Pascal
matrix and $B$ the explicit integer matrix above. Casting $B$ to the rationals gives
$RB=BR=I_n$. The empty case is also proved here.

Source: T. M. Richardson, *The Reciprocal Pascal Matrix*,
[arXiv:1405.6315v1, Theorem 3.2, p. 3](https://arxiv.org/pdf/1405.6315v1#page=3).
Richardson attributes the conjecture to Robert Israel in §1, p. 1. -/
public theorem integer_inverse (n : ℕ) :
    reciprocalPascal n * (reciprocalPascalInv n).map (Int.castRingHom ℚ) = 1 ∧
      (reciprocalPascalInv n).map (Int.castRingHom ℚ) * reciprocalPascal n = 1 := by
  have hL : L n * (L n).adjugate = 1 := by rw [Matrix.mul_adjugate, lower_det, one_smul]
  have hL' : (L n).adjugate * L n = 1 := mul_eq_one_comm.mp hL
  exact inverse_products (factor_scaled super_dvd super_fold) hL (D_mul_W hL') (scale_unit n)

end ReciprocalPascal

end Matrix
