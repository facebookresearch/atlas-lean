/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Minimum error for trine signals with a fixed inconclusive rate

## i. The optimization

Three qubit signals on a common latitude occur with equal probabilities. A four-outcome
measurement may guess a label or return no guess. Its inconclusive probability is fixed
exactly, and the objective is the unconditional probability of a wrong guess.

## ii. The two regimes

The two diagonal contributions to the conclusive probability determine an upper bound
on success for every POVM. A covariant measurement realizes the best split. Beyond the
critical inconclusive rate the optimal error is one third of the conclusive probability.
-/

noncomputable section
open Matrix HermitianMat
open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.TrineInconclusive

/-- Phases $1,e^{2\pi i/3},e^{4\pi i/3}$ in real and imaginary coordinates. -/
private def phase : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -Real.sqrt 3 / 2⟩]
private lemma phase_norm (j : Fin 3) : ‖phase j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]; fin_cases j <;>
    norm_num [phase, Complex.normSq_apply] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
private lemma phase_sum : ∑ j, phase j = 0 := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, phase] <;> ring
private lemma phase_unit (j : Fin 3) : phase j * star (phase j) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]; norm_num
/-- **Latitude trine signals.** The qubit ket with label $k=0,1,2$ is
$\cos\theta\,|0\rangle+e^{2\pi i k/3}\sin\theta\,|1\rangle$.

Source: E. Bagan, R. Muñoz-Tapia, G. A. Olivares-Rentería and J. A. Bergou,
Phys. Rev. A 86 (2012), 040303, [DOI](https://doi.org/10.1103/PhysRevA.86.040303),
read in [arXiv:1206.4145v1, trine example, p. 4](https://arxiv.org/pdf/1206.4145v1#page=4). -/
public def trine (θ : ℝ) (k : Fin 3) : Ket Qubit :=
  ⟨![(Real.cos θ : ℂ), phase k * (Real.sin θ : ℂ)], by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]⟩
/-- A measurement on the three signals, with a separate inconclusive outcome. -/
private abbrev Test := POVM (Option (Fin 3)) Qubit
/-- Conditional probability for one input and one outcome. -/
private abbrev pr (M : Test) (θ : ℝ) (k : Fin 3) (j : Option (Fin 3)) : ℝ :=
  M.measure (MState.pure (trine θ k)) j
/-- **Attainable errors at a fixed inconclusive probability.** All four-outcome qubit
POVMs compete. Average over the three equally likely inputs, prescribe the probability
of no guess to be exactly $Q$, and count a wrong guess without conditioning on a guess.

Source: Bagan et al., Phys. Rev. A 86 (2012), 040303,
[DOI](https://doi.org/10.1103/PhysRevA.86.040303), read in
[arXiv:1206.4145v1, (1)–(3), p. 2](https://arxiv.org/pdf/1206.4145v1#page=2) and
[(16), p. 4](https://arxiv.org/pdf/1206.4145v1#page=4). -/
@[expose] public def errors (θ Q : ℝ) : Set ℝ :=
  {e | ∃ M : POVM (Option (Fin 3)) Qubit,
    (∑ k, (M.measure (MState.pure (trine θ k)) none : ℝ)) / 3 = Q ∧
    e = (∑ k, ∑ j : Fin 3, if j = k then 0 else
      (M.measure (MState.pure (trine θ k)) (some j) : ℝ)) / 3}
/-- Diagonal entries of an effect, which are real. -/
private abbrev diagR (T : HermitianMat Qubit ℂ) (i : Qubit) := (T.mat i i).re
private lemma born (M : Test) (θ : ℝ) (k : Fin 3) (j : Option (Fin 3)) :
    pr M θ k j = Real.cos θ ^ 2 * diagR (M.mats j) 0 + Real.sin θ ^ 2 * diagR (M.mats j) 1+
    2 * Real.cos θ * Real.sin θ * (phase k * (M.mats j).mat 0 1).re := by
  let T := M.mats j; let z := phase k; let c := Real.cos θ; let s := Real.sin θ
  change inner ℝ T (MState.pure (trine θ k)).M = _
  rw [inner_eq_re_trace]
  change (T.mat * vecMulVec (trine θ k).vec (star (trine θ k).vec)).trace.re = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (star (c : ℂ) * (T.mat 0 0 * c + T.mat 0 1 * (z * s)) +
    star (z * (s : ℂ)) * (T.mat 1 0 * c + T.mat 1 1 * (z * s))).re = _
  have cross : T.mat 1 0 = star (T.mat 0 1) := (congrFun₂ T.H.eq 1 0).symm
  have eq : star (c : ℂ) * (T.mat 0 0 * c + T.mat 0 1 * (z * s)) +
      star (z * (s : ℂ)) * (T.mat 1 0 * c + T.mat 1 1 * (z * s)) =
      (c : ℂ) ^ 2 * T.mat 0 0 + (s : ℂ) ^ 2 * T.mat 1 1 +
      (c : ℂ) * s * ((z * T.mat 0 1) + star (z * T.mat 0 1)) := by
    rw [cross]
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
    have unit := phase_unit k
    change z * star z = 1 at unit
    rw [RCLike.star_def] at unit
    linear_combination (s : ℂ) ^ 2 * T.mat 1 1 * unit
  rw [eq]; change _ = c ^ 2 * diagR T 0 + s ^ 2 * diagR T 1 + 2 * c * s * (z * T.mat 0 1).re
  simp [diagR, Complex.mul_re, Complex.mul_im, RCLike.star_def, ← Complex.ofReal_pow]; ring
private lemma avg (M : Test) (θ : ℝ) (j : Option (Fin 3)) :
    (∑ k, pr M θ k j) / 3 =
      Real.cos θ ^ 2 * diagR (M.mats j) 0 + Real.sin θ ^ 2 * diagR (M.mats j) 1 := by
  simp_rw [born, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul,
    phase_sum]
  simp [diagR]
  ring
private lemma bookkeeping (M : Test) (θ : ℝ) :
    (∑ k, pr M θ k none) / 3 + (∑ k, pr M θ k (some k)) / 3+
      (∑ k, ∑ j : Fin 3, if j = k then 0 else pr M θ k (some j)) / 3 = 1 := by
  have each k : pr M θ k none + pr M θ k (some k) +
      (∑ j : Fin 3, if j = k then 0 else pr M θ k (some j)) = 1 := by
    have h := (M.measure (MState.pure (trine θ k))).normalized; rw [Fintype.sum_option] at h
    change pr M θ k none+∑ j, pr M θ k (some j) = 1 at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp only [ite_true, zero_add]
    rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj))]; linarith
  have h := congrArg (fun f : Fin 3 → ℝ ↦ ∑ k, f k) (funext each)
  simp only [Finset.sum_add_distrib] at h
  norm_num at h
  linarith
private lemma dnonneg (T : HermitianMat Qubit ℂ) (h : 0 ≤ T) (i : Qubit) : 0 ≤ diagR T i :=
  (Complex.nonneg_iff.mp (HermitianMat.zero_le_iff.mp h).diag_nonneg).1
private lemma off_bound (T : HermitianMat Qubit ℂ) (h : 0 ≤ T) :
    ‖T.mat 0 1‖ ≤ Real.sqrt (diagR T 0) * Real.sqrt (diagR T 1) := by
  have pos := HermitianMat.zero_le_iff.mp h
  have de := (Complex.nonneg_iff.mp pos.det_nonneg).1; rw [Matrix.det_fin_two] at de
  have off : T.mat 1 0 = star (T.mat 0 1) := (congrFun₂ T.H.eq 1 0).symm
  rw [off, RCLike.star_def, Complex.mul_conj, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re] at de
  have im : (T.mat 0 0).im = 0 := (Complex.nonneg_iff.mp (pos.diag_nonneg (i := 0))).2.symm
  rw [im, zero_mul, sub_zero] at de
  rw [← Real.sqrt_mul (dnonneg T h 0)]
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm]
  exact sub_nonneg.mp de

/-- Sum of the labelled effects' diagonal entries, before weighting by the input. -/
private abbrev total (M : Test) (i : Qubit) := ∑ j : Fin 3, diagR (M.mats (some j)) i
private lemma budget (M : Test) (i : Qubit) : diagR (M.mats none) i + total M i = 1 := by
  have h := congrArg (fun T : HermitianMat Qubit ℂ ↦ (T.mat i i).re) M.normalized
  rw [Fintype.sum_option] at h
  simpa only [HermitianMat.mat_one, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
    Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply_eq, Complex.add_re, Complex.re_sum,
    Complex.one_re] using h
private lemma share (M : Test) (i : Qubit) : 0 ≤ total M i ∧ total M i ≤ 1 := by
  have pos j := dnonneg (M.mats j) (M.nonneg j) i
  exact ⟨Finset.sum_nonneg (fun j _ ↦ pos _), by linarith [budget M i, pos none]⟩
private lemma success (M : Test) (θ : ℝ) : ∑ k, pr M θ k (some k)=
    Real.cos θ ^ 2 * total M 0 + Real.sin θ ^ 2 * total M 1 +
    2 * Real.cos θ * Real.sin θ*∑ j : Fin 3, (phase j * (M.mats (some j)).mat 0 1).re := by
  simp only [born, Finset.sum_add_distrib, Finset.mul_sum, total]
private lemma bound (M : Test) (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    let A := Real.cos θ ^ 2 * total M 0
    let B := Real.sin θ ^ 2 * total M 1
    (∑ k, pr M θ k (some k)) ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
  let f (i : Qubit) (j : Fin 3) := diagR (M.mats (some j)) i
  have pos i j : 0 ≤ f i j := dnonneg _ (M.nonneg _) _
  have cross j : (phase j * (M.mats (some j)).mat 0 1).re ≤
      Real.sqrt (f 0 j) * Real.sqrt (f 1 j) := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, phase_norm, one_mul]
    exact off_bound _ (M.nonneg _)
  have cs := (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ cross j)).trans
    (Real.sum_sqrt_mul_sqrt_le _ (pos 0) (pos 1))
  dsimp only
  rw [success, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc,
    Real.sqrt_sq hs]
  apply add_le_add_right
  convert mul_le_mul_of_nonneg_left cs
    (show 0 ≤ 2 * Real.cos θ * Real.sin θ by positivity) using 1; ring
private lemma lower (θ Q e : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) (he : e ∈ errors θ Q) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A ≤ Real.cos θ ^ 2 ∧ B ≤ Real.sin θ ^ 2 ∧ A + B = 1 - Q ∧
      (2 / 3) * (1 - Q - Real.sqrt A * Real.sqrt B) ≤ e := by
  obtain ⟨M, hq, he⟩ := he; let c := Real.cos θ; let s := Real.sin θ
  let A := c ^ 2 * total M 0; let B := s ^ 2 * total M 1
  change (∑ k, pr M θ k none) / 3 = Q at hq
  have data := bookkeeping M θ; change _ / 3 + _ / 3 + _ / 3 = 1 at data
  change e = (∑ k, ∑ j : Fin 3, if j = k then 0 else pr M θ k (some j)) / 3 at he
  rw [hq, ← he] at data
  rw [avg] at hq; change c ^ 2 * diagR (M.mats none) 0 + s ^ 2 * diagR (M.mats none) 1 = Q at hq
  have ea := budget M 0
  have eb := budget M 1
  have norm : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have eq : A + B = 1 - Q := by dsimp [A, B]; linear_combination norm - hq + c ^ 2 * ea + s ^ 2 * eb
  have bnd := bound M θ hc hs
  change (∑ k, pr M θ k (some k)) ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) at bnd
  refine ⟨A, B, mul_nonneg (sq_nonneg _) (share M 0).1,
    mul_nonneg (sq_nonneg _) (share M 1).1, ?_, ?_, eq, by linarith⟩
  · exact mul_le_of_le_one_right (sq_nonneg _) (share M 0).2
  · exact mul_le_of_le_one_right (sq_nonneg _) (share M 1).2

/-- Unnormalized signal direction for the labelled effect with phase k. -/
private abbrev v (x y : ℝ) (k : Fin 3) : Qubit → ℂ := ![(x : ℂ), (y : ℂ) * phase k]
/-- One of the three outer-product effects, including its factor one third. -/
private def guess (x y : ℝ) (k : Fin 3) : HermitianMat Qubit ℂ :=
  (1 / 3 : ℝ) • (⟨vecMulVec (v x y k) (star (v x y k)),
    (Matrix.PosSemidef.outer_self_conj _).1⟩ : HermitianMat Qubit ℂ)
private lemma guess_pos (x y : ℝ) (k : Fin 3) : 0 ≤ guess x y k := by
  apply smul_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ))
  exact HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj _)
private lemma g0 (x y : ℝ) (k : Fin 3) : (guess x y k).mat 0 0 = ((x ^ 2 / 3 : ℝ) : ℂ) := by
  change (1 / 3 : ℝ) • ((x : ℂ) * star (x : ℂ)) = _
  push_cast
  simp [Complex.real_smul, RCLike.star_def]
  ring
private lemma g1 (x y : ℝ) (k : Fin 3) : (guess x y k).mat 1 1 = ((y ^ 2 / 3 : ℝ) : ℂ) := by
  change (1 / 3 : ℝ) • (((y : ℂ) * phase k) * star ((y : ℂ) * phase k)) = _; push_cast
  rw [star_mul']
  simp only [RCLike.star_def, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have h := phase_unit k; rw [RCLike.star_def] at h; linear_combination (y : ℂ) ^ 2 / 3 * h
private lemma gz (x y : ℝ) (k : Fin 3) :
    (guess x y k).mat 0 1 = ((x * y / 3 : ℝ) : ℂ) * star (phase k) := by
  change (1 / 3 : ℝ) • ((x : ℂ) * star ((y : ℂ) * phase k)) = _
  push_cast
  simp [Complex.real_smul, RCLike.star_def]
  ring
private lemma completeness (x y : ℝ) :
    ∑ k, guess x y k = HermitianMat.diagonal ℂ ![x ^ 2, y ^ 2] := by
  have off : ∑ k, (guess x y k).mat 0 1 = 0 := by
    simp_rw [gz, ← Finset.mul_sum, ← star_sum, phase_sum]; simp
  have rev : ∑ k, (guess x y k).mat 1 0 = 0 := by
    have h k : (guess x y k).mat 1 0 = star ((guess x y k).mat 0 1) :=
      (congrFun₂ (guess x y k).H.eq 1 0).symm
    simp_rw [h, ← star_sum, off]; simp
  apply HermitianMat.ext; ext i j; rw [HermitianMat.mat_finset_sum,
    Matrix.sum_apply]; fin_cases i <;> fin_cases j
  · change (∑ k, (guess x y k).mat 0 0) = _; simp_rw [g0]; simp [HermitianMat.diagonal]; ring
  · exact off
  · exact rev
  · change (∑ k, (guess x y k).mat 1 1) = _; simp_rw [g1]; simp [HermitianMat.diagonal]; ring
/-- Four effects, with the unused diagonal weight assigned to no guess. -/
private def covariant (x y : ℝ) (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) : Test where
  mats := fun o ↦ o.elim (HermitianMat.diagonal ℂ ![1 - x ^ 2, 1 - y ^ 2]) (guess x y)
  nonneg := by
    rintro (_ | k)
    · apply HermitianMat.zero_le_iff.mpr
      apply Matrix.PosSemidef.diagonal
      intro i
      fin_cases i <;> apply (RCLike.ofReal_nonneg (K := ℂ)).mpr
      · exact sub_nonneg.mpr hx
      · exact sub_nonneg.mpr hy
    · exact guess_pos _ _ _
  normalized := by
    rw [Fintype.sum_option]
    change _ + ∑ k, guess x y k = 1
    rw [completeness]
    apply HermitianMat.ext
    ext i j
    change Matrix.diagonal (fun k : Qubit ↦ ((![1 - x ^ 2, 1 - y ^ 2] k : ℝ) : ℂ)) i j +
      Matrix.diagonal (fun k : Qubit ↦ ((![x ^ 2, y ^ 2] k : ℝ) : ℂ)) i j =
        (1 : Matrix Qubit Qubit ℂ) i j
    fin_cases i <;> fin_cases j <;> simp
private lemma fraction (c a : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (h : a ≤ c ^ 2) :
    ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 ≤ 1 ∧ c * x = Real.sqrt a := by
  by_cases z : c = 0
  · subst c; have e : a = 0 := by nlinarith
    exact ⟨0, le_rfl, by norm_num, by simp [e]⟩
  · have cp := lt_of_le_of_ne hc (Ne.symm z)
    have l : Real.sqrt a ≤ c := (Real.sqrt_le_iff).mpr ⟨hc, h⟩
    let x := Real.sqrt a / c; have xn : 0 ≤ x := by dsimp [x]; positivity
    have xu : x ≤ 1 := (div_le_one cp).mpr l
    refine ⟨x, xn, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr xu) (add_nonneg zero_le_one xn)]
    · dsimp [x]; field_simp
private lemma attainable (θ Q A B : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ac : A ≤ Real.cos θ ^ 2) (bs : B ≤ Real.sin θ ^ 2)
    (ab : A + B = 1 - Q) :
    (2 / 3) * (1 - Q - Real.sqrt A * Real.sqrt B)∈errors θ Q := by
  let c := Real.cos θ; let s := Real.sin θ
  obtain ⟨x, xn, xu, cx⟩ := fraction c A hc ha ac; obtain ⟨y, yn, yu, sy⟩ := fraction s B hs hb bs
  let M := covariant x y xu yu
  have eqA : c ^ 2 * x ^ 2 = A := by rw [← mul_pow, cx, Real.sq_sqrt ha]
  have eqB : s ^ 2 * y ^ 2 = B := by rw [← mul_pow, sy, Real.sq_sqrt hb]
  have dx (k : Fin 3) : diagR (M.mats (some k)) 0 = x ^ 2 / 3 := by
    change ((guess x y k).mat 0 0).re = _
    rw [g0, Complex.ofReal_re]
  have dy (k : Fin 3) : diagR (M.mats (some k)) 1 = y ^ 2 / 3 := by
    change ((guess x y k).mat 1 1).re = _
    rw [g1, Complex.ofReal_re]
  have tx : total M 0 = x ^ 2 := by
    change (∑ k, diagR (M.mats (some k)) 0) = _
    simp_rw [dx]; simp; ring
  have ty : total M 1 = y ^ 2 := by
    change (∑ k, diagR (M.mats (some k)) 1) = _
    simp_rw [dy]; simp; ring
  have cross k : (phase k * (M.mats (some k)).mat 0 1).re = x * y / 3 := by
    change (phase k * (guess x y k).mat 0 1).re = _
    rw [gz, mul_left_comm, phase_unit, mul_one, Complex.ofReal_re]
  have prQ : (∑ k, pr M θ k none) / 3 = Q := by
    rw [avg]; change c ^ 2 * diagR (M.mats none) 0 + s ^ 2 * diagR (M.mats none) 1 = Q
    have u := budget M 0; have w := budget M 1; rw [tx] at u; rw [ty] at w
    have norm : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination c ^ 2 * u + s ^ 2 * w + norm - eqA - eqB - ab
  have succ : ∑ k, pr M θ k (some k) = 1 - Q + 2 * (Real.sqrt A * Real.sqrt B) := by
    rw [success, tx, ty]
    simp_rw [cross]
    change c ^ 2 * x ^ 2 + s ^ 2 * y ^ 2 + 2 * c * s * (∑ _ : Fin 3, x * y / 3) = _
    rw [eqA, eqB, ab, ← cx, ← sy]; simp; ring
  refine ⟨M, prQ, ?_⟩; have bk := bookkeeping M θ; rw [prQ, succ] at bk
  change _ = (∑ k, ∑ j : Fin 3, if j = k then 0 else pr M θ k (some j)) / 3; linarith

/-- **Minimum error at a fixed inconclusive rate for three trine signals.** For latitude
parameter $0\le\theta\le\pi/4$ and prescribed rate $Q\in[0,1]$, the least unconditional
error of a four-outcome POVM is $\tfrac23(1-Q-\sin\theta\sqrt{\cos^2\theta-Q})$ up to
$Q_c=\cos(2\theta)$, and $(1-Q)/3$ above it. Both bounds are attained. The measurement
is optimized over all POVMs, not just symmetric ones.

Source: E. Bagan, R. Muñoz-Tapia, G. A. Olivares-Rentería and J. A. Bergou, *Optimal
discrimination of quantum states with a fixed rate of inconclusive outcomes*, Phys. Rev.
A 86 (2012), 040303, [DOI](https://doi.org/10.1103/PhysRevA.86.040303), read in
[arXiv:1206.4145v1, (5), p. 2](https://arxiv.org/pdf/1206.4145v1#page=2) and
[(16) and Fig. 2, p. 4](https://arxiv.org/pdf/1206.4145v1#page=4). For the transformed
trine's minimum error the authors refer to Croke et al. [4] (as attributed, not read).
The direct bound using the two diagonal contributions is proved here. -/
public theorem minimum_error (θ Q : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi / 4)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ 1) : IsLeast (errors θ Q)
      (if Q ≤ Real.cos (2 * θ) then (2 / 3) * (1 - Q - Real.sin θ * Real.sqrt (Real.cos θ ^ 2 - Q))
       else (1 - Q) / 3) := by
  let c := Real.cos θ
  let s := Real.sin θ
  have hc : 0 ≤ c :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
  have norm : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have dc : Real.cos (2 * θ) = c ^ 2 - s ^ 2 := by
    rw [Real.cos_two_mul]; change 2 * c ^ 2 - 1 = _; linarith
  have cs : s ^ 2 ≤ c ^ 2 := by
    have hn : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  by_cases lo : Q ≤ Real.cos (2 * θ)
  · rw [ite_eq_left lo]; rw [dc] at lo
    have a0 : 0 ≤ c ^ 2 - Q := by linarith [sq_nonneg s]
    have att := attainable θ Q (c ^ 2 - Q) (s ^ 2) hc hs a0 (sq_nonneg s) (by linarith) le_rfl
      (by linarith)
    rw [Real.sqrt_sq hs, mul_comm (Real.sqrt (c ^ 2 - Q)) s] at att
    refine ⟨att, ?_⟩; intro e he
    obtain ⟨A, B, an, bn, ac, bs, total, eb⟩ := lower θ Q e hc hs he
    change B ≤ s ^ 2 at bs
    have ord : A * B ≤ (c ^ 2 - Q) * s ^ 2 := by
      have t : 0 ≤ A - s ^ 2 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr bs) t, congrArg (fun x : ℝ ↦ s ^ 2 * x) total]
    have root := Real.sqrt_le_sqrt ord
    rw [Real.sqrt_mul an, Real.sqrt_mul a0, Real.sqrt_sq hs] at root
    change (2 / 3) * (1 - Q - s * Real.sqrt (c ^ 2 - Q)) ≤ e
    linarith [mul_comm s (Real.sqrt (c ^ 2 - Q))]
  · rw [ite_eq_right lo]; rw [dc] at lo; let t := (1 - Q) / 2
    have tn : 0 ≤ t := by dsimp [t]; linarith
    have cap : t ≤ s ^ 2 := by dsimp [t]; linarith
    have att := attainable θ Q t t hc hs tn tn (cap.trans cs) cap (by dsimp [t]; ring)
    rw [Real.mul_self_sqrt tn] at att
    refine ⟨?_, ?_⟩
    · convert att using 1; dsimp [t]; ring
    · intro e he; obtain ⟨A, B, an, bn, _, _, total, eb⟩ := lower θ Q e hc hs he
      nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B), Real.sq_sqrt an, Real.sq_sqrt bn]

end PhyslibExt.QuantumInfo.TrineInconclusive
