/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Real

private lemma sample_finite {I X : Type*} [Fintype I] [Fintype X] (m : ℕ) (hm : 0 < m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (v : X → I → ℝ)
    (hv : ∀ x i, v x i ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t)
    (budget : (Fintype.card X : ℝ) * (2 * exp (-(m : ℝ) * t ^ 2 / 2)) < 1) :
    ∃ s : Fin m → I, ∀ x, |(𝔼 j, v x (s j)) - ∑ i, w i * v x i| < t := by
  classical
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let P  := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),norm]; simp)
  let μ : Fin m → Measure I := fun _ => P.toMeasure
  let (j : Fin m) : IsProbabilityMeasure (μ j) := inferInstanceAs (IsProbabilityMeasure P.toMeasure)
  let ν := Measure.pi μ
  let bad x := {s : Fin m → I | t ≤ |(𝔼 j, v x (s j)) - ∑ i, w i * v x i|}
  have lim x : ν.real (bad x) ≤ 2 * exp (-(m : ℝ) * t ^ 2 / 2) := by
    let Z (i : Fin m) (s : Fin m → I) := v x (s i)
    have meas : Measurable (v x) := measurable_of_finite _
    have ind : iIndepFun Z ν := iIndepFun_pi (fun _ => meas.aemeasurable)
    have cent i : (∫ s, Z i s ∂ν) = ∑ j, w j * v x j := by
      rw [show (∫ s, Z i s ∂ν) = ∫ j, v x j ∂P.toMeasure from
          integral_comp_eval meas.aestronglyMeasurable,
        P.integral_eq_tsum _ (by exact .of_finite),tsum_fintype]
      simp [P,PMF.ofFintype_apply,ENNReal.toReal_ofReal,hw]
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le ind
      (fun j => (meas.comp (measurable_pi_apply j)).aemeasurable)
      (fun j => .of_forall fun s => hv x _) ht
    simp_rw [cent] at h; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have mp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    convert h using 2
    · ext s; simp only [bad,Set.mem_ofPred_eq,Fintype.expect_eq_sum_div_card,Fintype.card_fin,Z]
      field_simp
    · congr 1; ring
  by_contra! fail
  have un : (⋃ x, bad x) = Set.univ := Set.eq_univ_of_forall fun s => by simpa [bad] using fail s
  have sum := measureReal_iUnion_fintype_le (μ := ν) bad
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  rw [un,probReal_univ] at sum
  have top := sum_le_sum (s := univ) (fun x _ => lim x)
  simp only [sum_const,card_univ,nsmul_eq_mul] at top; linarith

/-- **Sparse parity approximation in the uniform norm.** Let $f$ be a real table on $n\ge1$
sign bits, and let $L>0$ be the sum of the absolute uniform Fourier coefficients. For
$\delta>0$ and a positive integer $m$ with $m\delta^2\ge4nL^2$, one can select $m$ parities
(products of subsets of the input signs), each with a sign and allowing repetitions. Their
sum times $L/m$ approximates $f$ within strict error $\delta$ at every input. For a sign
target and $\delta=1$ the sign of the resulting sum is exactly the target everywhere.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §5.1, Theorem 5.12 and Corollary 5.13, p. 117. -/
theorem sparse_parity_approximation {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : BoolCube n → ℝ)
    {L δ : ℝ} (hL : L = ∑ S, |boolFourierCoeff n f S|) (pos : 0 < L) (hp : 0 < δ)
    (budget : 4 * n * L ^ 2 ≤ m * δ ^ 2) :
    ∃ (S : Fin m → Finset (Fin n)) (v : Fin m → Bool), ∀ x,
      |L * (𝔼 j, cubeVal (v j) * cubeChi n (S j) x) - f x| < δ := by
  classical
  let a := boolFourierCoeff n f; let w S := |a S|/L
  let vote (S) := decide (0 ≤ a S)
  have mass S : |a S| * cubeVal (vote S) = a S := by
    by_cases h : 0 ≤ a S
    · simp [vote,h,abs_of_nonneg h]
    · simp [vote,h,abs_of_neg (lt_of_not_ge h)]
  have mean x : (∑ S, w S*(cubeVal (vote S)*cubeChi n S x)) = f x/L := by
    conv_rhs => rw [← sum_boolFourierCoeff_mul_cubeChi f x,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl; intro S _
    dsimp only [w]; rw [div_mul_eq_mul_div, ← mul_assoc,mass,div_eq_mul_inv]
  have count : (Fintype.card (BoolCube n):ℝ)*(2*exp (-(m : ℝ)*(δ/L)^2/2)) < 1 := by
    have hd : -(m : ℝ)*(δ/L)^2/2 ≤ -2*n := by
      rw [div_pow]; field_simp [pos.ne']; nlinarith
    have base : 2 / exp 2 < (1:ℝ)/2 := (div_lt_iff₀ (exp_pos _)).mpr (by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [exp_one_gt_d9])
    have pow := pow_le_pow_of_le_one (by positivity : (0:ℝ) ≤ 2/exp 2)
      (by linarith : 2/exp 2 ≤ 1) hn
    have e : exp (-2*(n:ℝ)) = (exp 2)⁻¹^n := by rw [← exp_neg, ← exp_nat_mul]; congr 1; ring
    rw [card_boolCube,Nat.cast_pow,Nat.cast_ofNat]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) (by norm_num)) (by positivity))
    rw [e]; have id : (2:ℝ)^n*(2*(exp 2)⁻¹^n) = 2*(2/exp 2)^n := by rw [div_pow,inv_pow]; ring
    rw [id]; simp only [pow_one] at pow; linarith
  obtain ⟨s,ok⟩ := sample_finite m hm w (fun _ => div_nonneg (abs_nonneg _) pos.le)
    (by dsimp [w]; simp only [div_eq_mul_inv, ← sum_mul]; rw [← hL,mul_inv_cancel₀ pos.ne'])
    (fun x S => cubeVal (vote S)*cubeChi n S x)
    (fun x S => by
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;> cases e : vote S <;> norm_num [e,h])
    (δ/L) (div_nonneg hp.le pos.le) count
  refine ⟨s,fun j => vote (s j),?_⟩; intro x; have h := ok x; rw [mean] at h
  have aux := (mul_lt_mul_of_pos_left h pos); rw [← abs_of_pos pos, ← abs_mul] at aux
  simpa [mul_sub,abs_of_pos pos,mul_div_cancel₀ _ pos.ne',mul_div_assoc] using aux

end BooleanCube
