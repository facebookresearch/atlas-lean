/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Pure.Qubit
import QuantumInfo.Channels.Dual
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Fourier.ZMod

/-!
# The optimal universal qubit NOT gate

## i. The input and target

Use the normalized Dicke basis for the symmetric space of $N$ qubits. The target is the
orthogonal complement of one unknown pure input qubit, not its complex conjugate alone.

## ii. The Choi projector

Splitting off one qubit from a symmetric power, then applying the spin flip to this qubit,
gives an isometry. Its range projector, rescaled, is the Choi matrix of an optimal channel.
A finite phase average and a scalar beta integral bound the worst case for every channel.
-/

noncomputable section
open Matrix Set MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace PhyslibExt.QuantumInfo.UniversalQubitNOT

/-- Coordinates of the symmetric register, indexed by Hamming weight. -/
private abbrev S (N : ℕ) := Fin (N + 1)
/-- The amplitude at a given weight in the normalized Dicke basis. -/
private def amp (N : ℕ) (a b : ℂ) (k : S N) : ℂ :=
  Real.sqrt (N.choose k : ℝ) * a ^ (N - k.val) * b ^ k.val
private lemma norm_amp (N : ℕ) (a b : ℂ) (k : S N) : ‖amp N a b k‖ ^ 2 =
    (N.choose k : ℝ) * (‖a‖ ^ 2) ^ (N - k.val) * (‖b‖ ^ 2) ^ k.val := by
  simp [amp, norm_pow, mul_pow, Real.sq_sqrt]
  ring
private lemma normalized (N : ℕ) (ψ : Ket Qubit) : ∑ k, ‖amp N (ψ 0) (ψ 1) k‖ ^ 2 = 1 := by
  simp_rw [norm_amp]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (N.choose k : ℝ) * (‖ψ 0‖ ^ 2) ^ (N - k) * (‖ψ 1‖ ^ 2) ^ k)]
  have h := add_pow (‖ψ 1‖ ^ 2) (‖ψ 0‖ ^ 2) N
  have z : ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, add_comm, Ket.apply] using ψ.normalized'
  rw [z, one_pow] at h; rw [h]; apply Finset.sum_congr rfl; intro i _; ring

/-- **Identical pure qubits in symmetric coordinates.** The weight-$k$ Dicke amplitude of
$|\psi\rangle^{\otimes N}$ is $\sqrt{\binom Nk}\,\psi_0^{N-k}\psi_1^k$.

Source: V. Bužek, M. Hillery and R. F. Werner, *Optimal Manipulations with Qubits: Universal NOT
Gate*, read in [arXiv:quant-ph/9901053v1, p. 2](https://arxiv.org/pdf/quant-ph/9901053v1#page=2).
The authors use identical copies in the symmetric subspace; the normalized Dicke-coordinate
representation is defined here. -/
public def symmetricCopies (N : ℕ) (ψ : Ket Qubit) : Ket (Fin (N + 1)) :=
  ⟨amp N (ψ 0) (ψ 1), normalized N ψ⟩

/-- **Symmetric input amplitudes.** A Dicke basis vector is the normalized sum of the binary
words of weight $k$. Accordingly the coefficient is the amplitude of each such word times the
square root of the number of words.

Source: V. Bužek, M. Hillery and R. F. Werner, *Optimal Manipulations with Qubits: Universal NOT
Gate*, read in [arXiv:quant-ph/9901053v1, p. 2](https://arxiv.org/pdf/quant-ph/9901053v1#page=2),
for identical pure inputs on the symmetric subspace. The coordinate formula is written out here. -/
public lemma symmetricCopies_apply (N : ℕ) (ψ : Ket Qubit) (k : Fin (N + 1)) :
    symmetricCopies N ψ k = (Real.sqrt (N.choose k : ℝ) : ℂ) * ψ 0 ^ (N - k.val) * ψ 1 ^ k.val := by
  change amp N (ψ 0) (ψ 1) k = _; rw [amp]

/-- Real coefficient of the spin-zero row in the splitting isometry, before the spin flip. -/
private def a (N : ℕ) (k : S N) : ℝ := Real.sqrt ((N + 1 - k.val : ℕ) / (N + 1 : ℝ))
/-- Real coefficient of the spin-one row in the splitting isometry, before the spin flip. -/
private def b (N : ℕ) (k : S N) : ℝ := Real.sqrt ((k.val + 1 : ℝ) / (N + 1 : ℝ))
private lemma asq (N) (i : S N) : a N i ^ 2 = 1 - (i.val : ℝ) / (N + 1) := by
  rw [a, Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : i.val ≤ N + 1)]
  push_cast; field_simp
private lemma bsq (N) (i : S N) : b N i ^ 2 = (i.val + 1 : ℝ) / (N + 1) :=
  Real.sq_sqrt (by positivity)
private lemma achoose (N) (i : S N) :
    a N i * Real.sqrt ((N + 1).choose i.val : ℝ) = Real.sqrt (N.choose i.val : ℝ) := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  change (a N i * _) ^ 2 = _
  rw [mul_pow, asq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.choose_mul_succ_eq N i.val)
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : i.val ≤ N + 1), Nat.cast_add, Nat.cast_one] at h
  field_simp; linarith
private lemma bchoose (N) (i : S N) :
    b N i * Real.sqrt ((N + 1).choose (i.val + 1) : ℝ) = Real.sqrt (N.choose i.val : ℝ) := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  change (b N i * _) ^ 2 = _
  rw [mul_pow, bsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.add_one_mul_choose_eq N i.val)
  push_cast at h; field_simp; linarith

/-- The two nonzero entries for each input weight. The minus sign is the spin flip. -/
private def W (N : ℕ) : Matrix (Qubit × S N) (S (N + 1)) ℂ := of fun p j ↦
  if p.1 = 0 then (if j = p.2.succ then - (b N p.2 : ℂ) else 0)
  else (if j = p.2.castSucc then (a N p.2 : ℂ) else 0)
private lemma W_zero (N) (i : S N) (v : S (N + 1) → ℂ) :
    (W N *ᵥ v) (0, i) = -(b N i : ℂ) * v i.succ := by simp [W, Matrix.mulVec, dotProduct, ite_mul]
private lemma W_one (N) (i : S N) (v : S (N + 1) → ℂ) :
    (W N *ᵥ v) (1, i) = (a N i : ℂ) * v i.castSucc := by
  simp [W, Matrix.mulVec, dotProduct, ite_mul]
private lemma W_split (N) (α β : ℂ) : W N *ᵥ amp (N + 1) α β =
    fun p ↦ ![-β, α] p.1 * amp N α β p.2 := by
  funext ⟨q, i⟩; fin_cases q
  · change (W N *ᵥ amp (N + 1) α β) (0, i)= -β * amp N α β i
    rw [W_zero]; simp only [amp, Fin.val_succ, Nat.add_sub_add_right, pow_succ β]
    have e := congrArg Complex.ofReal (bchoose N i); push_cast at e
    linear_combination -(α ^ (N - i.val) * β ^ (i.val + 1)) * e
  · change (W N *ᵥ amp (N + 1) α β) (1, i) = α * amp N α β i
    rw [W_one]; simp only [amp, Fin.val_castSucc]
    have e := congrArg Complex.ofReal (achoose N i); push_cast at e
    rw [show N + 1 - i.val = (N - i.val) + 1 by omega, pow_succ α]
    linear_combination (α ^ ((N - i.val) + 1) * β ^ i.val) * e
private lemma W_iso (N) : (W N)ᴴ * W N = 1 := by
  ext i j
  let f (k : S (N + 1)) : ℝ := (k.val : ℝ) / (N + 1)
  have e0 (k : S N) : ((b N k : ℂ) ^ 2) = (f k.succ : ℂ) := by
    have h := congrArg Complex.ofReal (bsq N k); simpa [f] using h
  have e1 (k : S N) : ((a N k : ℂ) ^ 2) = 1 - (f k.castSucc : ℂ) := by
    have h := congrArg Complex.ofReal (asq N k); simpa [f] using h
  -- Each output row selects one weight. The squared splitting coefficients add to one.
  let D (k : S (N + 1)) : ℂ := if k = i then (if k = j then 1 else 0) else 0
  have zer (q : Qubit) (k : S N) : star (W N (q, k) i) * W N (q, k) j =
      if q = 0 then (f k.succ : ℂ) * D k.succ else (1 - (f k.castSucc : ℂ)) * D k.castSucc := by
    fin_cases q <;> simp only [W, of_apply]
    all_goals split_ifs <;> simp_all [D, pow_two, eq_comm]
  have sum0 : ∑ k : S N, f k.succ • D k.succ = ∑ k, f k • D k := by
    rw [Fin.sum_univ_succ (fun k ↦ f k • D k)]; simp [f]
  have sum1 : ∑ k : S N, (1 - (f k.castSucc : ℂ)) * D k.castSucc = ∑ k, (1 - (f k : ℂ)) * D k := by
    rw [Fin.sum_univ_castSucc (fun k ↦ (1 - (f k : ℂ)) * D k)]
    simp [f, Fin.last, show (N : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero N]
  change (∑ p : Qubit × S N, star (W N p i) * W N p j) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [zer]; simp only [ite_true, one_ne_zero, ite_false]
  have e0' : ∑ k : S N, (f k.succ : ℂ) * D k.succ = ∑ k : S (N + 1), (f k : ℂ) * D k := sum0
  rw [e0', sum1, ← Finset.sum_add_distrib]; simp only [← add_mul, add_sub_cancel, one_mul]
  simp [D, Matrix.one_apply]
private lemma W_trace (N) :
    (W N * (W N)ᴴ).traceLeft = ((N + 2 : ℝ) / (N + 1)) • (1 : Matrix (S N) (S N) ℂ) := by
  ext i j; change (∑ q : Qubit, (W N * (W N)ᴴ) (q, i) (q, j)) = _
  rw [Fin.sum_univ_two]
  change (W N *ᵥ (fun k ↦ star (W N (0, j) k))) (0, i) +
      (W N *ᵥ (fun k ↦ star (W N (1, j) k))) (1, i) = _
  rw [W_zero, W_one]; by_cases h : i = j
  · subst j
    simp [W, Complex.real_smul]; have z := congrArg Complex.ofReal (asq N i)
    have z' := congrArg Complex.ofReal (bsq N i)
    push_cast at z z'; have hn : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have zz : (1 : ℂ) - (i.val : ℂ) / (N + 1) + (i.val + 1 : ℂ) / (N + 1) = (N + 2) / (N + 1) := by
      field_simp; ring
    linear_combination z + z'+zz
  · simp [W, h]

/-- Real diagonal moment in the Dicke basis. -/
private def bern (L : ℕ) (k : S L) (t : ℝ) := (L.choose k : ℝ) * t ^ k.val * (1 - t) ^ (L - k.val)
-- Euler’s beta integral at positive integers gives the population average.
private lemma beta_moment (i j : ℕ) :
    (∫ t : ℝ in 0..1, t ^ i * (1 - t) ^ j) * ((i + j + 1).factorial : ℝ) =
      i.factorial * j.factorial := by
  have g := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (i : ℂ) + 1) (t := (j : ℂ) + 1)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
  rw [show (i : ℂ) + 1 + (j + 1) = ((i + j + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at g
  have b : Complex.betaIntegral ((i : ℂ) + 1) ((j : ℂ) + 1) =
      Complex.ofReal (∫ t : ℝ in 0..1, t ^ i * (1 - t) ^ j) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x _; simp [Complex.cpow_natCast]
  rw [b] at g; apply Complex.ofReal_injective; push_cast; exact (mul_comm _ _).trans g.symm
private lemma int_bern (L) (k : S L) : (∫ t : ℝ in 0..1, bern L k t) = (L + 1 : ℝ)⁻¹ := by
  have h := beta_moment k.val (L - k.val)
  have eq : k.val + (L - k.val) = L := by omega
  rw [eq, Nat.factorial_succ] at h; push_cast at h
  have hf := congrArg (fun m : ℕ ↦ (m : ℝ))
    (Nat.choose_mul_factorial_mul_factorial (show k.val ≤ L by omega)); push_cast at hf
  simp only [bern, mul_assoc, intervalIntegral.integral_const_mul]; field_simp
  have pos : (0 : ℝ) < L.factorial := by positivity
  apply (mul_left_inj' pos.ne').mp; linear_combination (L.choose k : ℝ) * h + hf

/-- Unit circle characters used to cancel off-diagonal matrix entries. -/
private abbrev char {L : ℕ} (j : ZMod (L + 1)) := ZMod.stdAddChar j
-- There are L + 1 phases: two distinct weights in [0,L] never alias.
private lemma char_orth (L : ℕ) (k l : S L) :
    ∑ j : ZMod (L + 1), star (char j) ^ k.val * (char j) ^ l.val =
      if k = l then (L + 1 : ℂ) else 0 := by
  have eq (j : ZMod (L + 1)) : star (char j) ^ k.val * (char j) ^ l.val =
      ZMod.stdAddChar (j * ((l.val : ZMod (L + 1)) - (k.val : ZMod (L + 1)))) := by
    change (starRingEnd ℂ) (ZMod.toCircle j : ℂ) ^ k.val * (ZMod.stdAddChar j) ^ l.val = _
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← ZMod.stdAddChar_apply, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1; simp [nsmul_eq_mul]; ring
  simp_rw [eq]; rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  have e : ((l.val : ZMod (L + 1)) - (k.val : ZMod (L + 1)) = 0) ↔ k = l := by
    rw [sub_eq_zero]; constructor
    · intro h; apply Fin.ext
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt l.isLt, Nat.mod_eq_of_lt k.isLt] using
        (congrArg ZMod.val h).symm
    · rintro rfl; rfl
  simp [e]
/-- The nonnegative amplitude at fixed population, before attaching the discrete phase. -/
private def slice (L : ℕ) (t : ℝ) (k : S L) : ℝ :=
  Real.sqrt (L.choose k) * Real.sqrt (1 - t) ^ (L - k.val) * Real.sqrt t ^ k.val
private lemma slice_sq (L) (k : S L) (t : ℝ) (ht : t ∈ Icc 0 1) : slice L t k ^ 2 = bern L k t := by
  unfold slice bern; simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm _ 2, Nat.mul_comm k.val 2]; simp only [pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ (L.choose k : ℝ)),
    Real.sq_sqrt ht.1, Real.sq_sqrt (sub_nonneg.mpr ht.2)]; ring
/-- The unit test qubit whose conjugate has the chosen phase. -/
private def sample (L) (t : ℝ) (ht : t ∈ Icc 0 1) (j : ZMod (L + 1)) : Ket Qubit where
  vec := ![(Real.sqrt (1 - t) : ℂ), star (char j) * (Real.sqrt t : ℂ)]
  normalized' := by simp [Fin.sum_univ_two, char, ZMod.stdAddChar_apply, Real.sq_sqrt ht.1,
                          Real.sq_sqrt (sub_nonneg.mpr ht.2)]
private lemma sample_amp (L) (t : ℝ) (ht : t ∈ Icc 0 1) (j : ZMod (L + 1)) (k : S L) :
    amp L (star (sample L t ht j 0)) (star (sample L t ht j 1)) k =
      (slice L t k : ℂ) * (char j) ^ k.val := by
  simp [amp, sample, Ket.apply, slice, mul_pow]; ring

/-- Average the quadratic form first in phase, then in the population of the second basis state. -/
private lemma average (L : ℕ) (H : Matrix (S L) (S L) ℂ) (c : ℝ)
    (lb : ∀ ψ : Ket Qubit, let v := amp L (star (ψ 0)) (star (ψ 1)); c ≤ (star v ⬝ᵥ (H *ᵥ v)).re) :
    c ≤ H.trace.re / (L + 1) := by
  have diag (t : ℝ) (ht : t ∈ Icc 0 1) : c ≤ ∑ k : S L, (H k k).re * bern L k t := by
    let m := L + 1
    let v (j : ZMod (L + 1)) (k : S L) := (slice L t k : ℂ) * (char j) ^ k.val
    have low (j) : c ≤ (star (v j) ⬝ᵥ (H *ᵥ (v j))).re := by
      have h := lb (sample L t ht j); dsimp only at h
      simpa only [show amp L (star (sample L t ht j 0)) (star (sample L t ht j 1)) = v j
        from funext (sample_amp L t ht j)] using h
    have row (k l : S L) : ∑ j : ZMod (L + 1), star (v j k) * (H k l * v j l) =
        if k = l then (L + 1 : ℂ) * H k k * bern L k t else 0 := by
      have f (j) : star (v j k) * (H k l * v j l) =
          ((slice L t k : ℂ) * H k l * slice L t l) *
            (star (char j) ^ k.val * (char j) ^ l.val) := by
        simp [v]; ring
      simp_rw [f]; rw [← Finset.mul_sum, char_orth]; split_ifs with e
      · subst l; have sq := congrArg Complex.ofReal (slice_sq L k t ht); push_cast at sq
        linear_combination (L + 1 : ℂ) * H k k * sq
      · ring
    have sum : ∑ j : ZMod (L + 1), star (v j) ⬝ᵥ (H *ᵥ (v j)) =
        (L + 1 : ℂ) * ∑ k : S L, H k k * bern L k t := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]; simp_rw [row]; simp [mul_assoc]
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ low j)
    rw [← Complex.re_sum, sum] at h; simp [Complex.mul_re, Complex.re_sum, ZMod.card] at h
    nlinarith [show 0 < (L : ℝ) + 1 by positivity]
  have q := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) (by norm_num)
    (f := fun _ ↦ c) (g := fun t ↦ ∑ k : S L, (H k k).re * bern L k t)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold bern; fun_prop) diag
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ by
    apply Continuous.intervalIntegrable; unfold bern; fun_prop)] at q
  simp_rw [intervalIntegral.integral_const_mul, int_bern] at q
  simpa [Matrix.trace, ← Finset.sum_mul, div_eq_mul_inv, Complex.re_sum] using q

/-- The qubit perpendicular to the input, with a fixed phase convention. -/
private def ortho (ψ : Ket Qubit) : Ket Qubit where
  vec := ![-star (ψ 1), star (ψ 0)]
  normalized' := by simpa [Fin.sum_univ_two, add_comm, Ket.apply] using ψ.normalized'
private lemma complement (ψ : Ket Qubit) : (MState.pure (ortho ψ)).m = 1 - (MState.pure ψ).m := by
  have h := congrArg Complex.ofReal ψ.normalized'; rw [Fin.sum_univ_two] at h; push_cast at h
  have z (i) : (starRingEnd ℂ) (ψ.vec i) * (ψ.vec i) = (‖ψ.vec i‖:ℂ) ^ 2 := Complex.conj_mul' _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ortho, Fin.isValue, Ket.apply, RCLike.star_def, Fin.zero_eta, Fin.mk_one,
      MState.pure_apply, cons_val_zero, cons_val_one, cons_val_fin_one, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg, neg_mul, neg_neg, Matrix.sub_apply,
      one_apply_eq, Nat.reduceAdd, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, one_apply_ne,
      zero_sub, neg_inj] <;> first | (ring; done) | linear_combination h + z 0 + z 1
/-- Trace pairing with the one-qubit complement. -/
private abbrev score {N : ℕ} (Λ : CPTPMap (S N) Qubit) (ψ : Ket Qubit) :=
  (((Λ (MState.pure (symmetricCopies N ψ))).m) * (1 - (MState.pure ψ).m)).trace.re
private lemma choi_score {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : CPTPMap ι Qubit)
    (x : Ket ι) (y : Ket Qubit) :
    (((Λ (MState.pure x)).m) * (MState.pure y).m).trace =
      let z := fun p : Qubit × ι ↦ y p.1 * star (x p.2)
      star z ⬝ᵥ (Λ.choi *ᵥ z) := by
  let X := (MState.pure x).m
  have e : (Λ (MState.pure x)).m = MatrixMap.of_choi_matrix Λ.choi X := by
    rw [MatrixMap.choi_map_inv]; rfl
  have elem (i j : Qubit) : (Λ (MState.pure x)).m i j =
      ∑ k : ι, ∑ l : ι, (MState.pure x).m k l * Λ.choi (i, k) (j, l) := by rw [e]; rfl
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, elem, MState.pure_apply,
    star_mul', star_star]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _; simp only [RCLike.star_def]; ring
private lemma score_eq {N : ℕ} (Λ : CPTPMap (S N) Qubit) (ψ : Ket Qubit) :
    let v := amp (N + 1) (star (ψ 0)) (star (ψ 1))
    score Λ ψ = (star v ⬝ᵥ (((W N)ᴴ * Λ.choi * W N) *ᵥ v)).re := by
  intro v; rw [score, ← complement, choi_score]; dsimp only
  have z : (fun p : Qubit × S N ↦ ortho ψ p.1 * star (symmetricCopies N ψ p.2)) = W N *ᵥ v := by
    rw [W_split]; funext p; simp [ortho, symmetricCopies, Ket.apply, amp]
  rw [z, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]
private lemma amp_unit (N) (ψ : Ket Qubit) :
    let v := amp N (star (ψ 0)) (star (ψ 1)); star v ⬝ᵥ v = 1 := by
  intro v
  have id (i : S N) : star (v i) * v i = ((‖amp N (ψ 0) (ψ 1) i‖ ^ 2 : ℝ) : ℂ) := by
    change (starRingEnd ℂ) _ * _ = _; rw [Complex.conj_mul']; push_cast; simp [v, amp, norm_pow]
  change ∑ i, star (v i) * v i = 1; simp_rw [id]; rw [← Complex.ofReal_sum, normalized]; rfl

/-- The unnormalized Choi matrix of the uniform optimizer. -/
private abbrev C (N : ℕ) := ((N + 1 : ℝ) / (N + 2)) • (W N * (W N)ᴴ)
/-- The channel with the normalized Choi projector onto the spin-flipped symmetric subspace. -/
private def channel (N : ℕ) : CPTPMap (S N) Qubit :=
  CPTPMap.CPTP_of_choi_PSD_Tr (M := C N)
    ((posSemidef_self_mul_conjTranspose _).smul
      (by positivity : 0 ≤ (N + 1 : ℝ) / (N + 2))) (by
    rw [C, Matrix.traceLeft_smul, W_trace, smul_smul]
    have eq : (N + 1 : ℝ) / (N + 2) * ((N + 2) / (N + 1)) = 1 := by field_simp
    rw [eq, one_smul])
private lemma uniform (N) (ψ : Ket Qubit) : score (channel N) ψ = (N + 1 : ℝ) / (N + 2) := by
  rw [score_eq]
  have eq : (channel N).choi = C N := CPTPMap.choi_of_CPTP_of_choi _
  have id : (W N)ᴴ * (W N * (W N)ᴴ) * W N = 1 := by
    rw [← Matrix.mul_assoc (W N)ᴴ, W_iso, Matrix.one_mul, W_iso]
  rw [eq, C, Matrix.mul_smul, Matrix.smul_mul, id, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, amp_unit]
  change (((N + 1 : ℝ) / (N + 2)) • (1 : ℂ)).re = _
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re]
private lemma bounded {N} (Λ : CPTPMap (S N) Qubit) : BddBelow (Set.range (score Λ)) := by
  refine ⟨0, ?_⟩; rintro t ⟨ψ, rfl⟩; rw [score, ← complement]
  exact (RCLike.nonneg_iff.mp ((Λ _).psd.trace_mul_nonneg (MState.pure _).psd)).1
private lemma upper (N) (Λ : CPTPMap (S N) Qubit) :
    (⨅ ψ : Ket Qubit, score Λ ψ) ≤ (N + 1 : ℝ) / (N + 2) := by
  let H := (W N)ᴴ * Λ.choi * W N
  have a := average (N + 1) H (⨅ ψ : Ket Qubit, score Λ ψ)
    (fun ψ ↦ (ciInf_le (bounded Λ) ψ).trans_eq (score_eq Λ ψ))
  have hP : (1 - W N * (W N)ᴴ).PosSemidef := by
    let P := W N * (W N)ᴴ
    have h : Pᴴ = P := (posSemidef_self_mul_conjTranspose _).1
    have id : P * P = P := by
      dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W N)ᴴ, W_iso, Matrix.one_mul]
    have ps := posSemidef_conjTranspose_mul_self (1 - P)
    simpa [conjTranspose_sub, h, Matrix.sub_mul, Matrix.mul_sub, id] using ps
  have z := (RCLike.nonneg_iff.mp (Λ.choi_PSD_of_CPTP.trace_mul_nonneg hP)).1
  have tr : H.trace.re ≤ (N + 1 : ℝ) := by
    change ((W N)ᴴ * Λ.choi * W N).trace.re ≤ _
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (W N * (W N)ᴴ)]
    change 0 ≤ (Λ.choi * (1 - W N * (W N)ᴴ)).trace.re at z
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, Λ.Tr_of_choi_of_CPTP] at z
    simpa [S, sub_nonneg] using z
  have den : (↑(N + 1) : ℝ) + 1 = N + 2 := by push_cast; ring
  rw [den] at a; exact a.trans (div_le_div_of_nonneg_right tr (by positivity))

/-- **Optimal worst-case fidelity of the universal qubit NOT.** On $N$ identical pure inputs in
the symmetric subspace, a channel can produce a single-qubit output with overlap exactly
$(N+1)/(N+2)$ with the orthogonal complement, for every input. No channel has a larger infimum
over the unknown input ket. The score is the overlap with the complement projector, not a square
root or the probability of reproducing the input. The formula here includes the empty input
register ($N=0$), for which optimal fidelity $1/2$ is proved here.

Source: V. Bužek, M. Hillery and R. F. Werner, *Optimal Manipulations with Qubits: Universal NOT
Gate*, read in arXiv:quant-ph/9901053v1,
[(2)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9901053v1#page=2)
and the [theorem on p. 3](https://arxiv.org/pdf/quant-ph/9901053v1#page=3). They give the optimal
worst-case error as $1/(N+2)$ and the uniformly attained complement fidelity as $(N+1)/(N+2)$. -/
public theorem optimal_universal_not (N : ℕ) :
    let f := fun (Λ : CPTPMap (Fin (N + 1)) Qubit) (ψ : Ket Qubit) ↦
      (((Λ (MState.pure (symmetricCopies N ψ))).m) * (1 - (MState.pure ψ).m)).trace.re
    IsGreatest {v | ∃ Λ : CPTPMap (Fin (N + 1)) Qubit, v = ⨅ ψ : Ket Qubit, f Λ ψ}
      ((N + 1 : ℝ) / (N + 2)) ∧
      ∃ Λ : CPTPMap (Fin (N + 1)) Qubit, ∀ ψ, f Λ ψ = (N + 1 : ℝ) / (N + 2) := by
  intro f; have point : ∀ ψ, f (channel N) ψ = (N + 1 : ℝ) / (N + 2) := uniform N
  refine ⟨⟨⟨channel N, ?_⟩, ?_⟩, channel N, point⟩
  · simp_rw [point]; simp
  · rintro v ⟨Λ, rfl⟩; exact upper N Λ

end PhyslibExt.QuantumInfo.UniversalQubitNOT
