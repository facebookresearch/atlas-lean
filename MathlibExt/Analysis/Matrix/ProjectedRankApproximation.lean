/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
public import MathlibExt.Analysis.Matrix.HermitianPseudoInverse
public import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided rank-constrained Frobenius approximation

For the target $A$ and factors $B,C$, project the target onto the column space of $B$ on the
left and the row space of $C$ on the right. Truncating an ordered SVD of this smaller problem
and applying the two Moore–Penrose inverses produces a minimizer for $\|A-BXC\|_F$.
No singular-value gap is required. A second form uses the existing real truncated SVD.
-/

open Matrix Finset WithLp
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace ProjectedApprox

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

private noncomputable def D {m n : ℕ} (s : Fin n → ℝ) : Mat m n :=
  Matrix.of fun i j ↦ if i.val = j.val then (s j : ℂ) else 0

/-- **Truncation of a rectangular complex singular value decomposition.**

Given unitary matrices $U,V$ and a rectangular diagonal with decreasing nonnegative entries
$σ_j$, keep the first $k$ diagonal positions, setting all remaining entries to zero. The
result in the original coordinates is $UΣ_kV^*$. A choice of singular bases is part of the
input, so this construction does not break ties by prescribing a preferred basis.

Source: S. Friedland and A. Torokhti, *Generalized rank-constrained matrix approximations*,
SIAM Journal on Matrix Analysis and Applications 29 (2007), no. 2, 656–659, read in
[arXiv:math/0603674v1, p. 1, after (1.1)](https://arxiv.org/pdf/math/0603674v1#page=1).
The paper defines the truncation for positive ranks; the zero truncation is included here. -/
@[expose] public noncomputable def cut {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  U.val * Matrix.of (fun i j ↦ if i.val = j.val then
    ((if j.val < k then s j else 0 : ℝ) : ℂ) else 0) * star V.val

/-- **Moore–Penrose inverse of a rectangular complex matrix via its Gram matrix.**

For a complex $m\times n$ matrix $A$, this $n\times m$ matrix is $(A^*A)^\dagger A^*$,
where the inverse of the Hermitian Gram matrix reciprocates its nonzero eigenvalues and
keeps its zero eigenspace at zero. This applies also to rank-deficient matrices.

Source: S. Friedland and A. Torokhti, *Generalized rank-constrained matrix approximations*,
SIAM Journal on Matrix Analysis and Applications 29 (2007), no. 2, 656–659, read in
[arXiv:math/0603674v1, p. 2, before Theorem 2.1](https://arxiv.org/pdf/math/0603674v1#page=2).
The authors use the SVD description of the Moore–Penrose inverse. The Gram construction
and its identification by the four Penrose equations are proved here. -/
@[expose] public noncomputable def pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin n) (Fin m) ℂ := (Aᴴ * A).spectralPseudoInverse * Aᴴ

section

variable {m n : ℕ}

/- The right support of `A` is the spectral support of its Gram matrix. -/
private theorem pinv_mul_eq_spectralSupport (A : Mat m n) :
    pinv A * A = (Aᴴ * A).spectralSupport := by
  rw [pinv, Matrix.mul_assoc,
    (isHermitian_conjTranspose_mul_self A).spectralPseudoInverse_mul_eq_spectralSupport]

/- The four Moore–Penrose equations for a rectangular complex matrix, with no rank assumption. -/
private theorem penrose (A : Mat m n) :
    A * pinv A * A = A ∧ pinv A * A * pinv A = pinv A ∧
    (A * pinv A)ᴴ = A * pinv A ∧ (pinv A * A)ᴴ = pinv A * A := by
  have hG := isHermitian_conjTranspose_mul_self A
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The Gram matrix kills the defect `pinv A * A - 1`, so `A` kills it too.
    have h : (Aᴴ * A) * (pinv A * A - 1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, pinv, Matrix.mul_assoc (Aᴴ * A).spectralPseudoInverse,
        ← Matrix.mul_assoc, hG.mul_spectralPseudoInverse_mul, sub_self]
    have h' := (conjTranspose_mul_self_mul_eq_zero A _).mp h
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at h'
  · rw [pinv_mul_eq_spectralSupport, pinv, ← Matrix.mul_assoc,
      spectralSupport_mul_spectralPseudoInverse]
  · simp only [pinv, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_spectralPseudoInverse, Matrix.mul_assoc]
  · rw [pinv_mul_eq_spectralSupport, conjTranspose_spectralSupport]

private lemma flip_hermitian_product {P Q R : Mat n n} (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (h : P * Q = R) : Q * P = R := by
  simpa only [conjTranspose_mul, hP.eq, hQ.eq, hR.eq] using congrArg Matrix.conjTranspose h

/- Any matrix satisfying the four Penrose equations for `A` equals `pinv A`. -/
private theorem eq_pinv_of_penrose {A : Mat m n} {X : Mat n m}
    (hAXA : A * X * A = A) (hXAX : X * A * X = X)
    (hAX : (A * X).IsHermitian) (hXA : (X * A).IsHermitian) : X = pinv A := by
  obtain ⟨hAPA, hPAP, hAP, hPA⟩ := penrose A
  have hl : A * X = A * pinv A := calc
    A * X = (A * pinv A) * (A * X) := by rw [← Matrix.mul_assoc, hAPA]
    _ = A * pinv A := flip_hermitian_product hAX hAP hAP (by rw [← Matrix.mul_assoc, hAXA])
  have hr : pinv A * A = X * A := calc
    pinv A * A = (pinv A * A) * (X * A) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAXA]
    _ = X * A := flip_hermitian_product hXA hPA hXA
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAPA])
  calc
    X = X * A * X := hXAX.symm
    _ = pinv A * A * X := by rw [hr]
    _ = pinv A * A * pinv A := by rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc]
    _ = pinv A := hPAP

end

/-- **Characterization of the complex Gram pseudoinverse by the Penrose equations.**

For a complex rectangular matrix $A$, a reverse-shaped matrix $G$ is its Moore–Penrose
inverse exactly when $AGA=A$, $GAG=G$, and both products $AG$ and $GA$ are Hermitian.
In this statement $A^\dagger$ is the explicit matrix $(A^*A)^\dagger A^*$.

Source: The characterization of the Gram formula by the four Penrose equations is proved
here. -/
public theorem eq_pinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (G : Matrix (Fin n) (Fin m) ℂ) :
    G = pinv A ↔ A * G * A = A ∧ G * A * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian := by
  constructor
  · rintro rfl
    exact penrose A
  · rintro ⟨hA, hG, hL, hR⟩
    exact eq_pinv_of_penrose hA hG hL hR

section

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private theorem frobenius_sq_eq_re_trace (X : Matrix m n 𝕜) :
    ‖X‖ ^ 2 = RCLike.re (Xᴴ * X).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp only [Real.rpow_two, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def, RCLike.conj_mul, map_sum, RCLike.re_ofReal_pow]

/- The squared Frobenius distance to any matrix fixed by `Z ↦ P * Z * Q` splits into
its squared distance from `P * A * Q` and the squared projection error. -/
private theorem frobenius_sub_sq_pythagoras {P : Matrix m m 𝕜} {Q : Matrix n n 𝕜}
    (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (A Z : Matrix m n 𝕜) (hZ : Z = P * Z * Q) :
    ‖A - Z‖ ^ 2 = ‖A - P * A * Q‖ ^ 2 + ‖P * A * Q - Z‖ ^ 2 := by
  let X := A - P * A * Q
  let Y := P * A * Q - Z
  have hX : P * X * Q = 0 := by
    have h : P * (P * A * Q) * Q = (P * P) * A * (Q * Q) := by simp only [Matrix.mul_assoc]
    simp only [X, Matrix.mul_sub, Matrix.sub_mul, h, hPP, hQQ, sub_self]
  have hY : P * (A - Z) * Q = Y := by simp only [Y, Matrix.mul_sub, Matrix.sub_mul, ← hZ]
  have hXY : (Xᴴ * Y).trace = 0 := calc
    _ = (Xᴴ * (P * (A - Z)) * Q).trace := by rw [Matrix.mul_assoc, hY]
    _ = ((P * X * Q)ᴴ * (A - Z)).trace := by
      rw [trace_mul_comm _ Q, conjTranspose_mul, conjTranspose_mul, hP.eq, hQ.eq]
      simp only [Matrix.mul_assoc]
    _ = 0 := by simp [hX]
  have hYX : (Yᴴ * X).trace = 0 := by
    simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, star_zero]
      using congrArg star hXY
  have hsplit : A - Z = X + Y := by dsimp [X, Y]; abel
  change ‖A - Z‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2
  rw [hsplit]
  simp only [frobenius_sq_eq_re_trace, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    trace_add, hXY, hYX, zero_add, add_zero, map_add]

end

section

private theorem tail_of_weights {n : ℕ} (k : ℕ) (d c : Fin n → ℝ)
    (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hsum : ((n - k : ℕ) : ℝ) ≤ ∑ i, c i) :
    (∑ i : Fin n with k ≤ i.val, d i) ≤ ∑ i, d i * c i := by
  by_cases hk : k < n
  · let j : Fin n := ⟨k, hk⟩
    have htail : (univ.filter fun i : Fin n ↦ k ≤ i.val) = Ici j := by
      ext i
      simp [j, Fin.le_def]
    -- Subtracting the threshold makes the tail nonpositive and the head nonnegative.
    have hshift (i : Fin n) : (if k ≤ i.val then d i - d j else 0) ≤ (d i - d j) * c i := by
      split_ifs with hi
      · simpa using mul_le_mul_of_nonpos_left (hc1 i) (sub_nonpos.mpr (hd (show j ≤ i from hi)))
      · exact mul_nonneg (sub_nonneg.mpr (hd (show i ≤ j from (Nat.lt_of_not_ge hi).le))) (hc0 i)
    have h := sum_le_sum fun i (_ : i ∈ univ) ↦ hshift i
    rw [← sum_filter] at h
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, htail,
      Fin.card_Ici] at h
    rw [htail]
    linarith only [h, mul_le_mul_of_nonneg_left hsum (hd0 j)]
  · have he (i : Fin n) : ¬ k ≤ i.val := not_le.mpr (i.isLt.trans_le (Nat.le_of_not_gt hk))
    simpa [he] using sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (hd0 i) (hc0 i))

end

section

private lemma sum_at_val {α : Type*} [AddCommMonoid α] {n : ℕ} (a : ℕ) (f : Fin n → α) :
    (∑ j, if a = j.val then f j else 0) = if h : a < n then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · have he (j : Fin n) : a = j.val ↔ (⟨a, h⟩ : Fin n) = j :=
      ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
    simp [he]
  · have he (j : Fin n) : a ≠ j.val := fun e ↦ h (e ▸ j.isLt)
    simp [he]

private lemma diagonal_energy {m n : ℕ} (s : Fin n → ℝ) (hpad : ∀ j, m ≤ j.val → s j = 0)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanLin (D s : Mat m n) x‖ ^ 2 = ∑ j, s j ^ 2 * ‖x j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : Fin m, ∑ j : Fin n, if i.val = j.val then s j ^ 2 * ‖x j‖ ^ 2 else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      change ‖∑ j, (if i.val = j.val then (s j : ℂ) else 0) * x j‖ ^ 2 = _
      simp only [ite_mul, zero_mul, sum_at_val]
      split_ifs <;> simp [mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      simp_rw [eq_comm (b := j.val)]
      rw [sum_at_val]
      split_ifs with h
      · rfl
      · simp [hpad j (Nat.le_of_not_gt h)]

/- Bessel's inequality applied to the conjugate of each row of the matrix. -/
private lemma matrix_energy_le {m n r : ℕ} (M : Mat m n)
    (z : Fin r → EuclideanSpace ℂ (Fin n)) (hz : Orthonormal ℂ z) :
    ∑ l, ‖toEuclideanLin M (z l)‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [sum_comm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two]
    refine sum_le_sum fun i _ ↦ ?_
    let v : EuclideanSpace ℂ (Fin n) := toLp 2 (star (M i))
    have he (l : Fin r) : ‖toEuclideanLin M (z l) i‖ = ‖inner ℂ (z l) v‖ := by
      rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct]
      change ‖M i ⬝ᵥ ofLp (z l)‖ = ‖ofLp (z l) ⬝ᵥ star (star (M i))‖
      rw [star_star, dotProduct_comm]
    simpa only [he, EuclideanSpace.norm_sq_eq v, v, PiLp.toLp_apply, Pi.star_apply, norm_star]
      using (hz.sum_inner_products_le (s := univ) v)
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

/- A complex matrix of rank at most `k` gives weights in `[0, 1]` of total mass at least
`n - k`. The diagonal energy counted by these weights is bounded by its approximation error. -/
private theorem exists_diagonal_kernel_weights {m n k : ℕ} (s : Fin n → ℝ)
    (hpad : ∀ j, m ≤ j.val → s j = 0) (Z : Mat m n) (hZ : Z.rank ≤ k) :
    ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, c j ≤ 1) ∧
      ((n - k : ℕ) : ℝ) ≤ ∑ j, c j ∧ (∑ j, s j ^ 2 * c j) ≤ ‖(D s : Mat m n) - Z‖ ^ 2 := by
  classical
  let K := (toEuclideanLin Z).ker
  let b := stdOrthonormalBasis ℂ K
  let z : Fin (Module.finrank ℂ K) → EuclideanSpace ℂ (Fin n) := fun l ↦ b l
  have hz : Orthonormal ℂ z := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let c (j : Fin n) := ∑ l, ‖z l j‖ ^ 2
  refine ⟨c, fun j ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _), ?_, ?_, ?_⟩
  · intro j
    simpa [c, EuclideanSpace.inner_single_right] using
      hz.sum_inner_products_le (s := univ) (EuclideanSpace.single j (1 : ℂ))
  · have hdim := (toEuclideanLin Z).finrank_range_add_finrank_ker
    have hrank : Module.finrank ℂ (toEuclideanLin Z).range = Z.rank :=
      (Z.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis).symm
    rw [hrank, finrank_euclideanSpace_fin] at hdim
    have hk : n - k ≤ Module.finrank ℂ K := by dsimp [K]; omega
    have hunit (l) : ‖z l‖ = 1 := b.norm_eq_one l
    simp only [c, sum_comm (γ := Fin n), ← EuclideanSpace.norm_sq_eq, hunit, one_pow,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hk
  · calc
      _ = ∑ l, ‖toEuclideanLin (D s : Mat m n) (z l)‖ ^ 2 := by
        simp_rw [diagonal_energy s hpad, c, mul_sum]
        exact sum_comm
      _ = ∑ l, ‖toEuclideanLin ((D s : Mat m n) - Z) (z l)‖ ^ 2 := by
        refine sum_congr rfl fun l _ ↦ ?_
        have hker : toEuclideanLin Z (z l) = 0 := (b l).property
        simp [map_sub, LinearMap.sub_apply, hker]
      _ ≤ _ := matrix_energy_le _ _ hz

/- The complex Eckart–Young lower bound for a rectangular diagonal matrix in Frobenius norm. -/
private theorem diagonal_tail_le_frobenius_sub_sq {m n k : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hanti : Antitone s) (hpad : ∀ j, m ≤ j.val → s j = 0)
    (Z : Mat m n) (hZ : Z.rank ≤ k) :
    (∑ j : Fin n with k ≤ j.val, s j ^ 2) ≤ ‖(D s : Mat m n) - Z‖ ^ 2 := by
  obtain ⟨c, hc0, hc1, hmass, henergy⟩ := exists_diagonal_kernel_weights s hpad Z hZ
  exact (tail_of_weights k (fun j ↦ s j ^ 2) c (fun i j hij ↦
    pow_le_pow_left₀ (hs j) (hanti hij) 2) (fun j ↦ sq_nonneg _) hc0 hc1 hmass).trans henergy

end

section

variable {m n : ℕ}

/- Keeping just the first `k` diagonal entries gives rank at most `k`. -/
private theorem rank_cut_le (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ)
    (s : Fin n → ℝ) (k : ℕ) : (cut U V s k).rank ≤ k := by
  classical
  change (U.val * (D (fun j ↦ if j.val < k then s j else 0) : Mat m n) * star V.val).rank ≤ k
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  let rows := univ.filter fun i : Fin m ↦ i.val < k
  refine (rank_le_card_of_support_subset _ rows ?_).trans ?_
  · rw [Function.support_subset_iff']
    intro i hi
    have hik : ¬i.val < k := fun h ↦ hi (mem_filter.mpr ⟨mem_univ i, h⟩)
    funext j
    by_cases hij : i.val = j.val
    · simp [Matrix.row, D, hij, hij ▸ hik]
    · simp [Matrix.row, D, hij]
  · calc
      rows.card ≤ (range k).card := card_le_card_of_injOn Fin.val
        (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ hij ↦ Fin.ext hij)
      _ = k := card_range k

private theorem norm_sq_factors (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ)
    (s : Fin n → ℝ) (hz : ∀ j, m ≤ j.val → s j = 0) :
    ‖U.val * (D s : Mat m n) * star V.val‖ ^ 2 = ∑ j, s j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  exact (sum_sq_singularValues_eq_sum_sq_norm_of_svd _ U.property V.property hz rfl).symm

/- A unitary change of coordinates preserves the rectangular Frobenius norm. -/
private theorem norm_unitary_factors (U : unitaryGroup (Fin m) ℂ)
    (V : unitaryGroup (Fin n) ℂ) (B : Mat m n) : ‖U.val * B * star V.val‖ = ‖B‖ := by
  obtain ⟨P, Q, t, -, -, hz, hB⟩ := exists_unitaryGroup_rectangularDiagonal_antitone m n B
  change B = P.val * D t * star Q.val at hB
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖U.val * B * star V.val‖ ^ 2 = ‖(U * P).val * (D t : Mat m n) * star (V * Q).val‖ ^ 2 := by
      rw [hB]
      simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    _ = ∑ j, t j ^ 2 := norm_sq_factors _ _ _ hz
    _ = ‖B‖ ^ 2 := by rw [hB, norm_sq_factors _ _ _ hz]

/- The squared Frobenius error on the diagonal is exactly the discarded sum of squares. -/
private theorem norm_sub_cut_diagonal_sq (s : Fin n → ℝ) (k : ℕ) (hz : ∀ j, m ≤ j.val → s j = 0) :
    ‖(D s : Mat m n) - D (fun j ↦ if j.val < k then s j else 0)‖ ^ 2 =
      ∑ j : Fin n with k ≤ j.val, s j ^ 2 := by
  let t (j : Fin n) : ℝ := if k ≤ j.val then s j else 0
  have ht : ∀ j, m ≤ j.val → t j = 0 := fun j hj ↦ by simp [t, hz j hj]
  have hD : (D s : Mat m n) - D (fun j ↦ if j.val < k then s j else 0) = D t := by
    ext i j
    by_cases hij : i.val = j.val <;> by_cases hj : j.val < k <;>
      simp [D, t, hij, hj, Nat.le_of_not_gt, Nat.not_le_of_lt]
  rw [hD]
  calc
    ‖(D t : Mat m n)‖ ^ 2 = ∑ j, t j ^ 2 := by
      simpa using norm_sq_factors (1 : unitaryGroup (Fin m) ℂ) (1 : unitaryGroup (Fin n) ℂ) t ht
    _ = _ := by simp [t, Finset.sum_filter, ite_pow]

/- A lower bound for rank-`k` approximation on the diagonal makes the explicit cut
of the given unitary factorization a best rank-`k` approximation. -/
private theorem cut_best_of_diagonal_bound (A : Mat m n) (U : unitaryGroup (Fin m) ℂ)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ) (k : ℕ)
    (hz : ∀ j, m ≤ j.val → s j = 0)
    (hA : A = U.val * D s * star V.val)
    (hbound : ∀ Z : Mat m n, Z.rank ≤ k → (∑ j : Fin n with k ≤ j.val, s j ^ 2) ≤
      ‖(D s : Mat m n) - Z‖ ^ 2) (Z : Mat m n) (hZ : Z.rank ≤ k) :
    ‖A - cut U V s k‖ ≤ ‖A - Z‖ := by
  have dist (B : Mat m n) : ‖A - U.val * B * star V.val‖ = ‖D s - B‖ := by
    rw [hA, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_unitary_factors]
  let W := star U.val * Z * V.val
  have hr : W.rank ≤ k := (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ)
  have hW : U.val * W * star V.val = Z := by
    calc
      _ = (U.val * star U.val) * Z * (V.val * star V.val) := by simp only [W, Matrix.mul_assoc]
      _ = Z := by rw [mem_unitaryGroup_iff.mp U.property, mem_unitaryGroup_iff.mp V.property,
                        Matrix.one_mul, Matrix.mul_one]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖A - cut U V s k‖ ^ 2 = ∑ j : Fin n with k ≤ j.val, s j ^ 2 := by
      change ‖A - U.val * D (fun j ↦ if j.val < k then s j else 0) * star V.val‖ ^ 2 = _
      rw [dist, norm_sub_cut_diagonal_sq s k hz]
    _ ≤ ‖D s - W‖ ^ 2 := hbound W hr
    _ = ‖A - Z‖ ^ 2 := by rw [← dist, hW]

end

section

private theorem lift_optimal {𝕜 : Type*} [RCLike 𝕜] {m n p q : ℕ}
    (A T : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜)
    (Bi : Matrix (Fin p) (Fin m) 𝕜) (C : Matrix (Fin q) (Fin n) 𝕜)
    (Ci : Matrix (Fin n) (Fin q) 𝕜) (k : ℕ) (hB : B * Bi * B = B) (hC : C * Ci * C = C)
    (hT : T.rank ≤ k)
    (hbest : ∀ Z : Matrix (Fin m) (Fin n) 𝕜, Z.rank ≤ k →
      ‖B * Bi * A * (Ci * C) - T‖ ≤ ‖B * Bi * A * (Ci * C) - Z‖)
    (hpy : ∀ F Z : Matrix (Fin m) (Fin n) 𝕜, Z = (B * Bi) * Z * (Ci * C) →
      ‖F - Z‖ ^ 2 = ‖F - (B * Bi) * F * (Ci * C)‖ ^ 2 + ‖(B * Bi) * F * (Ci * C) - Z‖ ^ 2) :
    (Bi * T * Ci).rank ≤ k ∧ ∀ Y : Matrix (Fin p) (Fin q) 𝕜, Y.rank ≤ k →
      ‖A - B * (Bi * T * Ci) * C‖ ≤ ‖A - B * Y * C‖ := by
  let proj (Z : Matrix (Fin m) (Fin n) 𝕜) := (B * Bi) * Z * (Ci * C)
  have hfix (Y : Matrix (Fin p) (Fin q) 𝕜) : B * Y * C = proj (B * Y * C) := by
    dsimp only [proj]
    calc
      _ = (B * Bi * B) * Y * (C * Ci * C) := by rw [hB, hC]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hproj (Z : Matrix (Fin m) (Fin n) 𝕜) : proj Z = B * (Bi * Z * Ci) * C := by
    simp only [proj, Matrix.mul_assoc]
  have hpp (Z : Matrix (Fin m) (Fin n) 𝕜) : proj Z = proj (proj Z) := by
    simpa only [← hproj] using hfix (Bi * Z * Ci)
  have rb (Y : Matrix (Fin p) (Fin q) 𝕜) : (B * Y * C).rank ≤ Y.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨(rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hT), ?_⟩
  intro Y hY
  have h₁ := hpy A (proj T) (hpp T)
  have h₂ := hpy A (B * Y * C) (hfix Y)
  have h₃ := hpy T (proj A) (hpp A)
  change ‖T - proj A‖ ^ 2 = ‖T - proj T‖ ^ 2 + ‖proj T - proj A‖ ^ 2 at h₃
  rw [norm_sub_rev T (proj A), norm_sub_rev (proj T) (proj A)] at h₃
  have hb : ‖proj A - T‖ ≤ ‖proj A - B * Y * C‖ := hbest _ ((rb Y).trans hY)
  change ‖A - proj T‖ ^ 2 = ‖A - proj A‖ ^ 2 + ‖proj A - proj T‖ ^ 2 at h₁
  change ‖A - B * Y * C‖ ^ 2 = ‖A - proj A‖ ^ 2 + ‖proj A - B * Y * C‖ ^ 2 at h₂
  rw [← hproj]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith [sq_nonneg ‖T - proj T‖, norm_nonneg (A - B * Y * C)]

end

section

open Matrix.EckartYoungFrobenius

variable {m n p q : ℕ}

/- The real truncated SVD attains the best rank-`k` error in the Frobenius norm itself. -/
private theorem real_trunc_best (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (truncSVD M k).rank ≤ k ∧ ∀ Z : Matrix (Fin m) (Fin n) ℝ, Z.rank ≤ k →
      ‖M - truncSVD M k‖ ≤ ‖M - Z‖ := by
  refine ⟨rank_truncSVD_le M k, fun Z hZ ↦ ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sub_truncSVD_sq]
  exact sum_sq_singularValues_le_frobenius_sub_sq M Z hZ

/- The real Moore–Penrose inverses give the absorption and Hermitian identities for
projection onto the columns of `B` and the rows of `C`. -/
private theorem real_moorePenrose_projectors (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) :
    B * B.moorePenrose * B = B ∧ C * C.moorePenrose * C = C ∧
      (B * B.moorePenrose).IsHermitian ∧ (C.moorePenrose * C).IsHermitian := by
  have hB := B.isMoorePenroseInverse_moorePenrose
  have hC := C.isMoorePenroseInverse_moorePenrose
  refine ⟨hB.1, hC.1, ?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.2.2.1
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.2.2.2

end


private theorem optimal_of_projectors {𝕜 : Type*} [RCLike 𝕜] {m n p q : ℕ}
    (A T : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜)
    (Bi : Matrix (Fin p) (Fin m) 𝕜) (C : Matrix (Fin q) (Fin n) 𝕜)
    (Ci : Matrix (Fin n) (Fin q) 𝕜) (k : ℕ) (hB : B * Bi * B = B) (hC : C * Ci * C = C)
    (hP : (B * Bi).IsHermitian) (hQ : (Ci * C).IsHermitian) (hT : T.rank ≤ k)
    (best : ∀ Z : Matrix (Fin m) (Fin n) 𝕜, Z.rank ≤ k →
      ‖B * Bi * A * (Ci * C) - T‖ ≤ ‖B * Bi * A * (Ci * C) - Z‖) :
    (Bi * T * Ci).rank ≤ k ∧ ∀ Y : Matrix (Fin p) (Fin q) 𝕜, Y.rank ≤ k →
      ‖A - B * (Bi * T * Ci) * C‖ ≤ ‖A - B * Y * C‖ := by
  have hPP : (B * Bi) * (B * Bi) = B * Bi := by rw [← Matrix.mul_assoc, hB]
  have hQQ : (Ci * C) * (Ci * C) = Ci * C := by
    simpa only [Matrix.mul_assoc] using congrArg (fun N ↦ Ci * N) hC
  exact lift_optimal A T B Bi C Ci k hB hC hT best (frobenius_sub_sq_pythagoras hP hPP hQ hQQ)

/-- **Friedland–Torokhti two-sided rank-constrained approximation.**

Let $A,B,C$ be complex matrices of sizes $m\times n,m\times p,q\times n$ and let $k\ge0$.
Set $M=BB^\dagger A C^\dagger C$. For any ordered singular value decomposition of $M$,
let $M_k=UΣ_kV^*$ retain its first $k$ singular values. Then $X=B^\dagger M_k C^\dagger$
has rank at most $k$ and minimizes $\|A-BYC\|_F$ over all $p\times q$ matrices $Y$ of
rank at most $k$. The factors may be rank deficient and the singular values may tie. No
uniqueness of the minimizer is asserted.

Source: S. Friedland and A. Torokhti, *Generalized rank-constrained matrix approximations*,
SIAM Journal on Matrix Analysis and Applications 29 (2007), no. 2, 656–659, read in
[arXiv:math/0603674v1, Theorem 2.1, (2.1)–(2.2), p. 2](https://arxiv.org/pdf/math/0603674v1#page=2).
The source states the optimizing formula for positive rank budgets. Frobenius optimality for
every choice of singular bases, including the zero budget, is proved here. -/
public theorem friedland_torokhti {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin p) ℂ) (C : Matrix (Fin q) (Fin n) ℂ)
    (k : ℕ) (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hanti : Antitone s) (hz : ∀ j, m ≤ j.val → s j = 0)
    (hM : B * pinv B * A * (pinv C * C) =
      U.val * Matrix.of (fun i j ↦ if i.val = j.val then (s j : ℂ) else 0) * star V.val) :
    let X := pinv B * cut U V s k * pinv C
    X.rank ≤ k ∧ ∀ Y : Matrix (Fin p) (Fin q) ℂ, Y.rank ≤ k →
      ‖A - B * X * C‖ ≤ ‖A - B * Y * C‖ := by
  have hbp := penrose B
  have hcp := penrose C
  apply optimal_of_projectors A _ B (pinv B) C (pinv C) k hbp.1 hcp.1 hbp.2.2.1 hcp.2.2.2
    (rank_cut_le U V s k)
  exact cut_best_of_diagonal_bound _ U V s k hz hM
    (fun Z hZ ↦ diagonal_tail_le_frobenius_sub_sq s hs hanti hz Z hZ)

/-- **Real two-sided approximation with the canonical truncated SVD.**

For real matrices $A,B,C$ of sizes $m\times n,m\times p,q\times n$ and a rank budget $k$,
let $T$ be the canonical real truncated SVD of $BB^\dagger A C^\dagger C$. Then the explicit
matrix $B^\dagger T C^\dagger$ has rank at most $k$ and minimizes $\|A-BYC\|_F$ among all
real $Y$ with rank at most $k$, without a full-rank or strict-gap assumption.

Source: S. Friedland and A. Torokhti, *Generalized rank-constrained matrix approximations*,
SIAM Journal on Matrix Analysis and Applications 29 (2007), no. 2, 656–659, read in
[arXiv:math/0603674v1, Theorem 2.1, (2.1)–(2.2), p. 2](https://arxiv.org/pdf/math/0603674v1#page=2).
The real formulation using the canonical truncated SVD, also for $k=0$, is derived here. -/
public theorem friedland_torokhti_real {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) :
    let X := B.moorePenrose *
      EckartYoungFrobenius.truncSVD (B * B.moorePenrose * A * (C.moorePenrose * C)) k *
        C.moorePenrose
    X.rank ≤ k ∧ ∀ Y : Matrix (Fin p) (Fin q) ℝ, Y.rank ≤ k →
      ‖A - B * X * C‖ ≤ ‖A - B * Y * C‖ := by
  obtain ⟨hB, hC, hP, hQ⟩ := real_moorePenrose_projectors B C
  obtain ⟨hr, hb⟩ := real_trunc_best (B * B.moorePenrose * A * (C.moorePenrose * C)) k
  exact optimal_of_projectors A _ B _ C _ k hB hC hP hQ hr hb

end ProjectedApprox
