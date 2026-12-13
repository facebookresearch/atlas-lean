/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Perfect transfer in an engineered spin chain

An engineered nearest-neighbor Hamiltonian mirrors the chain in its one-excitation sector.

## i. Overview

There are $n+1$ sites, numbered from $0$ to $n$. In the one-excitation sector the ket $|j\rangle$
means that only site $j$ is excited. Coupling neighboring sites $j$ and $j+1$ with strength
$\sqrt{(j+1)(n-j)}/2$ gives a tridiagonal hopping Hamiltonian $H$. The amplitude for transfer
from the first site to the last at time $t$ is $(-i\sin(t/2))^n$. At time $\pi$ the whole
sector is reflected, with the same phase $(-i)^n$ on every site. This does not assert mirror
inversion in sectors with more than one excitation.

## ii. Key results

* `EngineeredSpinTransfer.endpoint_amplitude` computes the end-to-end matrix element of the
  actual matrix exponential at every real time.
* `EngineeredSpinTransfer.mirror_at_pi` identifies the entire one-excitation propagator at time
  $\pi$, so it gives the reflected state for every superposition in that sector.

## iii. Table of contents

* A. Commuting flips and their exponential
* B. The cube transition amplitudes
* C. Reduction to normalized Hamming-weight columns
* D. Perfect transfer and mirror inversion

## iv. References

M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum Spin
Networks*, Phys. Rev. Lett. 92 (2004), 187902, [DOI](https://doi.org/10.1103/PhysRevLett.92.187902),
read in [arXiv:quant-ph/0309131v2](https://arxiv.org/pdf/quant-ph/0309131v2), (12)–(15), p. 3,
and (16)–(17), p. 4. They identify the restricted Hamiltonian with a spin rotation, give its
endpoint amplitude and transfer time, and describe the column projection, motivated by [13].
The works cited as [13] were not consulted here. The all-site mirror identity in this sector
is proved here. The coupling scale is their $\lambda=1$.
-/

@[expose] public section

noncomputable section

open Finset Matrix NormedSpace Complex
open scoped Matrix Matrix.Norms.Operator

namespace EngineeredSpinTransfer

/-! ## A. Commuting flips and their exponential -/

variable {n : ℕ}

/-- Vertices of the binary cube, represented by their occupied coordinates. -/
private abbrev W (n : ℕ) :=
  Finset (Fin n)

/-- The $n+1$ chain sites, labeled by Hamming weight. -/
private abbrev S (n : ℕ) :=
  Fin (n + 1)

/-- Toggle one coordinate of a cube vertex. -/
private def flip (k : Fin n) (x : W n) :=
  if k ∈ x then x.erase k else insert k x

private lemma bitflip (k i : Fin n) (x : W n) :
    i ∈ flip k x ↔ if i = k then i ∉ x else i ∈ x := by unfold flip; split_ifs <;> simp_all

private lemma flip2 (k : Fin n) (x : W n) : flip k (flip k x) = x := by
  ext i
  simp only [bitflip]; split_ifs <;> simp_all

private lemma flipcomm (k l : Fin n) (x : W n) : flip k (flip l x) = flip l (flip k x) := by
  ext i; simp only [bitflip]; split_ifs <;> simp_all

/-- Permutation matrix of a single coordinate flip. -/
private def flipMat (k : Fin n) : Matrix (W n) (W n) ℂ :=
  .of fun x y ↦ if flip k x = y then 1 else 0

private lemma flipRow {J : Type*} (k : Fin n) (B : Matrix (W n) J ℂ) (x : W n) (y : J) :
    (flipMat k * B) x y = B (flip k x) y := by simp [Matrix.mul_apply, flipMat, ite_mul]

private lemma square (k : Fin n) : flipMat k * flipMat k = 1 := by
  ext x y; rw [flipRow]
  simp [flipMat, flip2, Matrix.one_apply]

private lemma comm (k l : Fin n) : Commute (flipMat k) (flipMat l) := by
  ext x y
  rw [flipRow, flipRow]; simp [flipMat, flipcomm l k]

-- Multiplication on either side is a continuous linear map, even for a rectangular bridge.
private lemma exp_inter {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (A : Matrix m m ℂ) (B : Matrix l l ℂ) (D : Matrix m l ℂ) (h : A * D = D * B) :
    NormedSpace.exp A * D = D * NormedSpace.exp B := by
  have pw (j : ℕ) : A ^ j * D = D * B ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        pow_succ B]
  have eA :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map
      (mulRightLinearMap m ℂ D).toAddMonoidHom
      (show Continuous (fun M : Matrix m m ℂ ↦ M * D) from
        continuous_id.matrix_mul continuous_const)
  have eB :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map
      (mulLeftLinearMap l ℂ D).toAddMonoidHom
      (show Continuous (fun M : Matrix l l ℂ ↦ D * M) from
        continuous_const.matrix_mul continuous_id)
  change HasSum (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • A ^ j) * D) (NormedSpace.exp A * D) at eA
  change HasSum (fun j : ℕ ↦ D * ((j.factorial : ℂ)⁻¹ • B ^ j)) (D * NormedSpace.exp B) at eB
  simp only [Matrix.smul_mul, pw] at eA; simp only [Matrix.mul_smul] at eB
  exact eA.unique eB

private lemma scalarExp {m : Type*} [Fintype m] [DecidableEq m] (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix m m ℂ)) = Complex.exp z • 1 := by
  have h (z : ℂ) : z • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ ↦ z) := by
    ext i j
    by_cases hh : i = j <;> simp [hh]
  rw [h, Matrix.exp_diagonal, h]; congr 1; ext i; simp [Complex.exp_eq_exp_ℂ]

/-- Complex time coefficient for one half-strength flip. -/
private def z (t : ℝ) : ℂ :=
  (-((t / 2 : ℝ) : ℂ)) * Complex.I

/-- Amplitude to leave one bit unchanged. -/
private def a (t : ℝ) : ℂ :=
  (Real.cos (t / 2) : ℝ)

/-- Amplitude to toggle one bit. -/
private def b (t : ℝ) : ℂ :=
  -(Real.sin (t / 2) : ℂ) * Complex.I

-- The ranges of I+X and I−X separate the two eigenvalues of one involution.
private lemma flipExp (t : ℝ) (k : Fin n) :
    NormedSpace.exp (z t • flipMat k) = a t • 1 + b t • flipMat k := by
  let X := flipMat k
  have hp : (z t • X) * (1 + X) = (1 + X) * (z t • 1) := by
    simp [Matrix.mul_add, X, square, add_comm]
  have hm : (z t • X) * (1 - X) = (1 - X) * ((-z t) • 1) := by
    simp [Matrix.mul_sub, X, square, smul_sub]
  have p := exp_inter _ _ _ hp; have m := exp_inter _ _ _ hm
  have ez : Complex.exp (z t) = a t + b t := by
    unfold z a b
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]; simp
  have mz : Complex.exp (-z t) = a t - b t := by
    unfold z a b
    rw [neg_mul, neg_neg, Complex.exp_ofReal_mul_I]; ring
  rw [scalarExp, ez, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one] at p
  rw [scalarExp, mz, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one] at m
  ext i j; have h1 := congrFun₂ p i j; have h2 := congrFun₂ m i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at *
  linear_combination (h1 + h2) / 2

/-! ## B. The cube transition amplitudes -/

/-- One coordinate of the transition kernel with only the flips in a given set active. -/
private def coeff (t : ℝ) (s : Finset (Fin n)) (x y : W n) (i : Fin n) : ℂ :=
  if i ∈ s then (if (i ∈ x ↔ i ∈ y) then a t else b t)
  else (if (i ∈ x ↔ i ∈ y) then 1 else 0)

/-- Product transition kernel for a chosen set of active coordinates. -/
private def ker (t : ℝ) (s : Finset (Fin n)) : Matrix (W n) (W n) ℂ :=
  .of fun x y ↦ ∏ i, coeff t s x y i

private lemma knil (t : ℝ) : ker t (∅ : Finset (Fin n)) = 1 := by
  ext x y; by_cases h : x = y
  · simp [ker, coeff, h, Matrix.one_apply]
  · obtain ⟨k, hk⟩ : ∃ k, ¬(k ∈ x ↔ k ∈ y) := by by_contra! hn; exact h (Finset.ext hn)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [coeff, hk])

private lemma kstep (t : ℝ) (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (a t • 1 + b t • flipMat k) * ker t s = ker t (insert k s) := by
  ext x y
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, flipRow]
  change
    a t * (∏ i, coeff t s x y i) + b t * (∏ i, coeff t s (flip k x) y i) =
      ∏ i, coeff t (insert k s) x y i
  rw [← Finset.mul_prod_erase _ _ (mem_univ k), ←
    Finset.mul_prod_erase _ (coeff t s (flip k x) y) (mem_univ k), ←
    Finset.mul_prod_erase _ (coeff t (insert k s) x y) (mem_univ k)]
  have h1 :
    (∏ i ∈ univ.erase k, coeff t s (flip k x) y i) = ∏ i ∈ univ.erase k, coeff t s x y i :=
    by apply Finset.prod_congr rfl; intro i hi; simp [coeff, bitflip, (mem_erase.mp hi).1]
  have h2 :
    (∏ i ∈ univ.erase k, coeff t (insert k s) x y i) = ∏ i ∈ univ.erase k, coeff t s x y i :=
    by apply Finset.prod_congr rfl; intro i hi; simp [coeff, (mem_erase.mp hi).1]
  rw [h1, h2]
  by_cases hx : k ∈ x <;> by_cases hy : k ∈ y <;> simp [coeff, hk, hx, hy, bitflip]

/-- Cube adjacency matrix: sum of unit-weight flip matrices. -/
private def cube (n : ℕ) : Matrix (W n) (W n) ℂ :=
  ∑ k, flipMat k

private lemma cube_exp (t : ℝ) : NormedSpace.exp (z t • cube n) = ker t univ := by
  let f := fun k : Fin n ↦ z t • flipMat k
  have cm (s : Finset (Fin n)) : (s : Set (Fin n)).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ _ ↦ ((comm i j).smul_left (z t)).smul_right (z t)
  have h (s : Finset (Fin n)) : NormedSpace.exp (∑ i ∈ s, f i) = ker t s := by
    induction s using Finset.induction_on with
    | empty => simp [knil]
    | @insert k s hk ih =>
      rw [Matrix.exp_sum_of_commute _ _ (cm _)]
      erw [Finset.noncommProd_insert_of_notMem s k (fun i ↦ NormedSpace.exp (f i)) _ hk, ←
        Matrix.exp_sum_of_commute _ _ (cm s), ih]
      change NormedSpace.exp (z t • flipMat k) * _ = _; rw [flipExp, kstep t s k hk]
  simpa [cube, Finset.smul_sum, f] using h univ

private lemma endCube (t : ℝ) : ker t (univ : W n) univ ∅ = b t ^ n := by simp [ker, coeff]

private lemma piCube (x y : W n) :
    ker Real.pi univ x y = if y = xᶜ then (-Complex.I) ^ n else 0 := by
  by_cases h : y = xᶜ
  · simp [ker, coeff, h, a, b]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∈ x ↔ i ∈ y := by
      by_contra! hn; apply h; ext i
      simp only [mem_compl]; specialize hn i; tauto
    rw [ite_eq_right h]; exact Finset.prod_eq_zero (mem_univ i) (by simp [coeff, hi, a])

/-! ## C. Reduction to normalized Hamming-weight columns -/

/-- Square root of the number of cube vertices of a given weight. -/
private def coeffNorm (n k : ℕ) : ℝ :=
  Real.sqrt (n.choose k)

/-- Unscaled hopping coefficient as a product of two square roots. -/
private def edge (n k : ℕ) : ℝ :=
  Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((n - k : ℕ) : ℝ)

private lemma norm_step (k : ℕ) (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) / coeffNorm n k = edge n k / coeffNorm n (k + 1) ∧
      ((n - k : ℕ) : ℝ) / coeffNorm n (k + 1) = edge n k / coeffNorm n k := by
  let h := Real.sqrt ((k + 1 : ℕ) : ℝ); let g := Real.sqrt ((n - k : ℕ) : ℝ)
  have pos (j : ℕ) (hj : j ≤ n) : 0 < coeffNorm n j :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hj)
  have eq : coeffNorm n (k + 1) * h = coeffNorm n k * g := by
    unfold coeffNorm h g
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1
    exact_mod_cast Nat.choose_succ_right_eq n k
  have h2 : h * h = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have g2 : g * g = ((n - k : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  constructor
  · apply (div_eq_div_iff (pos k hk.le).ne' (pos (k + 1) hk).ne').mpr
    change _ = (h * g) * _; rw [← h2]; linear_combination h * eq
  · apply (div_eq_div_iff (pos (k + 1) hk).ne' (pos k hk.le).ne').mpr
    change _ = (h * g) * _; rw [← g2]; linear_combination -g * eq

/-- Number of occupied coordinates, as a chain label. -/
private def weight (x : W n) : S n :=
  ⟨x.card, Nat.lt_succ_of_le (by simpa using x.card_le_univ)⟩

/-- Normalized Hamming-weight columns from (16), mapping site kets to cube states. -/
private def D (n : ℕ) : Matrix (W n) (S n) ℂ :=
  .of fun x j ↦ if weight x = j then ((coeffNorm n j : ℂ))⁻¹ else 0

/-- Twice the physical tridiagonal hopping Hamiltonian. -/
private def hop (n : ℕ) : Matrix (S n) (S n) ℂ :=
  .of fun i j ↦
    if i.val = j.val + 1 then (edge n j : ℂ)
    else if j.val = i.val + 1 then (edge n i : ℂ) else 0

private lemma Dmul {T : Type*} (B : Matrix (S n) T ℂ) (x : W n) (j : T) :
    (D n * B) x j = (coeffNorm n x.card : ℂ)⁻¹ * B (weight x) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (weight x)]
  · simp [D, weight]
  · intro i _ hi; simp [D, Ne.symm hi]
  · simp

-- Every occupied coordinate lowers the weight by one; every unoccupied one raises it.
private lemma cubeD (x : W n) (j : S n) :
    (cube n * D n) x j =
      (if x.card = j.val + 1 then (x.card : ℂ) / (coeffNorm n j : ℂ) else 0) +
        (if j.val = x.card + 1 then ((n - x.card : ℕ) : ℂ) / (coeffNorm n j : ℂ) else 0) := by
  rw [cube, Matrix.sum_mul, Matrix.sum_apply]; simp only [flipRow]
  have h (i : Fin n) :
    D n (flip i x) j =
      (if i ∈ x then (if x.card = j.val + 1 then (coeffNorm n j : ℂ)⁻¹ else 0) else 0) +
        (if i ∈ xᶜ then (if j.val = x.card + 1 then (coeffNorm n j : ℂ)⁻¹ else 0) else 0) := by
    by_cases hi : i ∈ x
    · have hx := Finset.card_pos.mpr ⟨i, hi⟩
      have hh : x.card - 1 = j.val ↔ x.card = j.val + 1 := by omega
      simp [D, weight, flip, hi, Fin.ext_iff, Finset.card_erase_of_mem hi, hh]
    · simp [D, weight, flip, hi, Fin.ext_iff, Finset.card_insert_of_notMem hi, eq_comm]
  have csum (s : W n) (c : ℂ) : (∑ i, if i ∈ s then c else 0) = (s.card : ℂ) * c := by
    rw [← Finset.sum_filter]; simp
  simp_rw [h]; rw [Finset.sum_add_distrib, csum, csum, Finset.card_compl, Fintype.card_fin]
  split_ifs <;> ring

private lemma relation : cube n * D n = D n * hop n := by
  ext x j; rw [cubeD, Dmul]
  change
    _ =
      _ *
        (if x.card = j.val + 1 then (edge n j : ℂ)
        else if j.val = x.card + 1 then (edge n x.card : ℂ) else 0)
  by_cases h : x.card = j.val + 1
  · have hn : x.card ≤ n := by simpa using x.card_le_univ
    have hj : j.val < n := by omega
    have q := (norm_step (n := n) j.val hj).1
    simp only [h, ite_true, show ¬j.val = j.val + 1 + 1 by omega, ite_false, add_zero]
    rw [mul_comm, ← div_eq_mul_inv]; exact_mod_cast q
  · by_cases hj : j.val = x.card + 1
    · have hc : x.card < n := by have := j.isLt; omega
      have q := (norm_step (n := n) x.card hc).2
      simp only [hj, show ¬x.card = x.card + 1 + 1 by omega, ite_false, ite_true, zero_add]
      rw [mul_comm, ← div_eq_mul_inv]; exact_mod_cast q
    · simp [h, hj]

private lemma layer (j : S n) : (univ.filter fun x : W n ↦ weight x = j).card = n.choose j := by
  have hh : (univ.filter fun x : W n ↦ weight x = j) = univ.powersetCard j := by
    ext x
    simp [weight, Fin.ext_iff]
  rw [hh, Finset.card_powersetCard]; simp

private lemma gram : (D n)ᴴ * D n = 1 := by
  ext i j; rw [Matrix.mul_apply]; by_cases h : i = j
  · subst j
    have hin (x : W n) :
      (D n)ᴴ i x * D n x i = if weight x = i then ((coeffNorm n i : ℂ)⁻¹) ^ 2 else 0 := by
      by_cases hx : weight x = i <;> simp [Matrix.conjTranspose_apply, D, hx, pow_two]
    simp_rw [hin]; rw [← Finset.sum_filter, Finset.sum_const, layer]
    simp only [nsmul_eq_mul, Matrix.one_apply_eq]
    have hq := Real.sq_sqrt (show 0 ≤ (n.choose i : ℝ) by positivity)
    have hp : coeffNorm n i ≠ 0 :=
      (Real.sqrt_pos.2
          (show 0 < (n.choose i : ℝ) by
            exact_mod_cast Nat.choose_pos (by omega : i.val ≤ n))).ne'
    have hc : (coeffNorm n i : ℂ) ^ 2 = (n.choose i : ℂ) := by exact_mod_cast hq
    rw [← hc]; field_simp [show (coeffNorm n i : ℂ) ≠ 0 by exact_mod_cast hp]
  · rw [Matrix.one_apply_ne h]; apply Finset.sum_eq_zero; intro x _
    by_cases hi : weight x = i <;> simp [D, Matrix.conjTranspose_apply, hi, h]

private lemma transported (t : ℝ) : ker t univ * D n = D n * NormedSpace.exp (z t • hop n) :=
  by rw [← cube_exp]; apply exp_inter; simp only [Matrix.smul_mul, Matrix.mul_smul, relation]

private lemma firstCol (x : W n) : D n x 0 = if x = ∅ then 1 else 0 := by
  by_cases h : x = ∅ <;> simp [D, weight, coeffNorm, h, Fin.ext_iff]

private lemma hit (t : ℝ) : NormedSpace.exp (z t • hop n) (Fin.last n) 0 = b t ^ n := by
  have h := congrFun₂ (transported (n := n) t) univ 0; rw [Dmul, Matrix.mul_apply] at h
  simp only [firstCol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true,
    endCube] at h
  simpa [coeffNorm, weight, Fin.last] using h.symm

/-- Permutation matrix reversing the chain sites. -/
private def reversal (n : ℕ) : Matrix (S n) (S n) ℂ :=
  .of fun i j ↦ if i.rev = j then 1 else 0

private lemma wcompl (x : W n) : weight xᶜ = (weight x).rev := by
  apply Fin.ext
  simp [weight, Fin.rev, Finset.card_compl]

private lemma phaseStep : ker Real.pi univ * D n = D n * ((-Complex.I) ^ n • reversal n) := by
  ext x j; rw [Dmul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [piCube, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  change _ = _ * ((-Complex.I) ^ n * (if (weight x).rev = j then 1 else 0))
  by_cases hh : (weight x).rev = j
  · rw [← hh]
    simp [D, coeffNorm, weight, Fin.rev, Finset.card_compl,
      Nat.choose_symm (show x.card ≤ n by simpa using x.card_le_univ), mul_comm]
  · simp [D, wcompl, hh]

private lemma mirror : NormedSpace.exp (z Real.pi • hop n) = (-Complex.I) ^ n • reversal n := by
  have h :
    D n * NormedSpace.exp (z Real.pi • hop n) = D n * ((-Complex.I) ^ n • reversal n) :=
    (transported _).symm.trans phaseStep
  have h' := congrArg (fun B ↦ (D n)ᴴ * B) h
  simp only [← Matrix.mul_assoc, gram, Matrix.one_mul] at h'; exact h'


/-! ## D. Perfect transfer and mirror inversion -/

/-- **Nearest-neighbor coupling for perfect state transfer.** On a chain with $n+1$ sites,
numbered $0,\ldots,n$, the strength between $j$ and $j+1$ is $\sqrt{(j+1)(n-j)}/2$ for
$0\le j<n$. This takes the overall coupling scale to be one.

Source: M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum
Spin Networks*, Phys. Rev. Lett. 92 (2004), 187902,
[DOI](https://doi.org/10.1103/PhysRevLett.92.187902), read in
[arXiv:quant-ph/0309131v2, (12)–(14), p. 3](https://arxiv.org/pdf/quant-ph/0309131v2#page=3). -/
def coupling (n j : ℕ) : ℝ := Real.sqrt ((j + 1 : ℕ) * (n - j : ℕ) : ℕ) / 2

/-- **One-excitation Hamiltonian of the engineered chain.** In the basis whose $j$th ket puts
the single excitation at site $j$, the diagonal and all non-neighbor entries vanish. Each
neighboring pair has the same real coupling in both directions.

Source: M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum
Spin Networks*, Phys. Rev. Lett. 92 (2004), 187902,
[DOI](https://doi.org/10.1103/PhysRevLett.92.187902), read in
[arXiv:quant-ph/0309131v2, (12)–(14), p. 3](https://arxiv.org/pdf/quant-ph/0309131v2#page=3). -/
def hamiltonian (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦
  if i.val = j.val + 1 then (coupling n j : ℂ)
  else if j.val = i.val + 1 then (coupling n i : ℂ) else 0

/-- **Time evolution in the one-excitation sector.** For real time $t$, the propagator is the
matrix exponential $\exp(-itH)$ of the engineered hopping Hamiltonian $H$ in units $\hbar=1$.
Its row $i$, column $j$ is the amplitude to arrive at site $i$ from site $j$.

Source: M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum
Spin Networks*, Phys. Rev. Lett. 92 (2004), 187902,
[DOI](https://doi.org/10.1103/PhysRevLett.92.187902), read in
[arXiv:quant-ph/0309131v2, (13)–(14), p. 3](https://arxiv.org/pdf/quant-ph/0309131v2#page=3). -/
def propagator (n : ℕ) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • hamiltonian n)

private lemma scaled (t : ℝ) : propagator n t = NormedSpace.exp (z t • hop n) := by
  unfold propagator; congr 1; ext i j
  simp only [hamiltonian, hop, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp [coupling, Nat.cast_mul, edge, z, Complex.ofReal_mul, Complex.ofReal_div] <;>
    ring

/-- **Exact amplitude from the first site to the last.** For the engineered chain of $n+1$
sites, the one-excitation evolution for any real time $t$ takes the initial ket $|0\rangle$
to a state whose amplitude at $|n\rangle$ is $(-i\sin(t/2))^n$. This is the complex
amplitude, not its squared magnitude. In particular transfer is perfect at $t=\pi$.

Source: M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum
Spin Networks*, Phys. Rev. Lett. 92 (2004), 187902,
[DOI](https://doi.org/10.1103/PhysRevLett.92.187902), read in
[arXiv:quant-ph/0309131v2, (13)–(15), p. 3](https://arxiv.org/pdf/quant-ph/0309131v2#page=3),
with the normalized column projection (16)–(17), p. 4. The authors attribute the inspiration for
the column method to [13]; those works were not consulted here. -/
theorem endpoint_amplitude (n : ℕ) (t : ℝ) :
    propagator n t (Fin.last n) 0 = (-Complex.I * (Real.sin (t / 2) : ℂ)) ^ n := by
  rw [scaled, hit]; congr 1; unfold b; ring

/-- **Mirror inversion on the whole one-excitation sector.** At time $\pi$ the engineered
chain takes every site ket $|j\rangle$ to $(-i)^n |n-j\rangle$. Thus every one-excitation
superposition is reflected with the same phase, while all amplitudes off the reversed diagonal
vanish. The one-site chain ($n=0$) is included. This is not a claim about the many-excitation
sectors of the spin network.

Source: M. Christandl, N. Datta, A. Ekert and A. J. Landahl, *Perfect State Transfer in Quantum
Spin Networks*, Phys. Rev. Lett. 92 (2004), 187902,
[DOI](https://doi.org/10.1103/PhysRevLett.92.187902), read in
[arXiv:quant-ph/0309131v2, (14)–(15), p. 3](https://arxiv.org/pdf/quant-ph/0309131v2#page=3),
with (16)–(17), p. 4.
The authors give the endpoint amplitude and perfect endpoint transfer. The full mirror equality
on the one-excitation sector is proved here. -/
theorem mirror_at_pi (n : ℕ) : propagator n Real.pi =
    (-Complex.I) ^ n • Matrix.of (fun i j : Fin (n + 1) ↦ if i.rev = j then 1 else 0) := by
  rw [scaled]; exact mirror

end EngineeredSpinTransfer
