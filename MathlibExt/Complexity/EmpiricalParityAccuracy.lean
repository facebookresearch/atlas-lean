/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open BooleanCube Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators

/-- **Estimating one parity coefficient from labeled examples.**
Let $f$ be a sign rule on $n$ uniform bits and choose a coordinate set $S$. For positive
accuracy $e$ and failure tolerance $d$, each at most $1/2$, draw $m$ independent labeled
examples, with $m$ the ceiling of $2\ln(2/d)/e^2$. Average the labels multiplied by their
$S$-parities. The probability of absolute error greater than $e$ is at most $d$. Reading
the selected bits and one label per example takes $m(|S|+1)$ reads, at most $m(n+1)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 3.30, p. 80. The book gives an order-of-growth sample and
time bound; the explicit sample constant and operation count for the empirical estimate are
proved here. -/
theorem empirical_parity_accuracy {n : ℕ} (f : BoolCube n → Bool) (S : Finset (Fin n))
    (e d : Set.Ioc (0 : ℝ) (1 / 2)) :
    let m := ⌈2 * log (2 / (d : ℝ)) / (e : ℝ)^2⌉₊
    let w := Measure.uniformOfFinset (univ : Finset (BoolCube n))
    let μ := Measure.pi (fun _ : Fin m => w)
    let a := boolFourierCoeff n (fun x => cubeVal (f x)) S
    let estimate := fun x : Fin m → BoolCube n =>
      (∑ i, cubeVal (f (x i)) * cubeChi n S (x i)) / (m : ℝ)
    μ.real {x | |estimate x-a| > (e:ℝ)} ≤ (d:ℝ) ∧ m*(S.card+1) ≤ m*(n+1) := by
  classical
  intro m w μ a estimate
  constructor; swap
  · gcongr; exact (S.card_le_univ.trans_eq (Fintype.card_fin n))
  let hw : IsProbabilityMeasure w := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simpa only [Set.mem_univ,Finset.filter_true_of_mem (fun _ _ => trivial)] using
      ENNReal.div_self (show ((univ : Finset (BoolCube n)).card:ℝ≥0∞)≠0 by positivity)
        (by finiteness)⟩
  let _ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let V x := cubeVal (f x)*cubeChi n S x
  have mV : Measurable V := measurable_of_finite _
  have integr : Integrable V w := Integrable.of_finite
  have avg : (∫ x,V x ∂w)=a := by
    rw [integral_fintype integr]; dsimp only [a,boolFourierCoeff]; rw [sum_div]
    apply sum_congr rfl; intro x _; simp [measureReal_def,w,V,div_eq_inv_mul]
  have bound x : |V x|=1 := by
    have h (b : Bool) : |cubeVal b|=1 := by cases b <;> norm_num [cubeVal]
    simp [V,cubeChi,abs_mul,Finset.abs_prod,h]
  let Y (x : BoolCube n) := V x-a
  have sg : HasSubgaussianMGF Y 1 w := by
    have H := hasSubgaussianMGF_of_mem_Icc (μ := w) (X := V) (a := -1) (b := 1)
      mV.aemeasurable (.of_forall fun x => abs_le.mp (bound x).le)
    norm_num [avg,Y] at H ⊢; exact H
  have ep := e.property.1; have dp := d.property.1; have dmax := d.property.2
  have logpos : 0<log (2/(d:ℝ)) := log_pos ((lt_div_iff₀ dp).mpr (by linarith))
  have cap : 2*log (2/(d:ℝ))/(e:ℝ)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have mp : 0<(m:ℝ) := (div_pos (mul_pos two_pos logpos) (sq_pos_of_pos ep)).trans_le cap
  have one (Z : BoolCube n → ℝ) (z : HasSubgaussianMGF Z 1 w) :
      μ.real {x : Fin m → BoolCube n | (m:ℝ)*e ≤ ∑ i,Z (x i)} ≤ (d:ℝ)/2 := by
    have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_pi (μ := fun _ : Fin m => w) (X := fun _ => Z)
        (fun _ => (measurable_of_finite _).aemeasurable)) (s := univ)
      (fun i _ => HasSubgaussianMGF.of_map
        (measurePreserving_eval (fun _ : Fin m => w) i).aemeasurable
        (by rw [(measurePreserving_eval (fun _ : Fin m => w) i).map_eq]; exact z))
      (mul_nonneg mp.le ep.le)
    apply H.trans; rw [← exp_log (div_pos dp two_pos)]; apply exp_le_exp.mpr
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,NNReal.coe_natCast]
    have C := (div_le_iff₀ (sq_pos_of_pos ep)).mp cap
    rw [log_div dp.ne' (by norm_num)] at *; rw [log_div (by norm_num) dp.ne'] at C
    field_simp; nlinarith [mul_le_mul_of_nonneg_left C mp.le]
  have ZZ := one Y sg; have NN := one (-Y) sg.neg
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add ZZ NN) |>.trans_eq (by ring))
  apply measureReal_mono _ (measure_ne_top _ _); intro x hx
  change (e:ℝ) < |(∑ i,V (x i))/(m:ℝ)-a| at hx
  have E : (∑ i,Y (x i))=(∑ i,V (x i))-(m:ℝ)*a := by simp [Y,sum_sub_distrib]
  rcases lt_abs.mp hx with H|H
  · left; change (m:ℝ)*e≤∑ i,Y (x i); rw [E]
    have :=  (lt_div_iff₀ mp).mp (by linarith : (e:ℝ)+a < (∑ i,V (x i))/(m:ℝ))
    linarith
  · right; change (m:ℝ)*e≤∑ i,-Y (x i); rw [sum_neg_distrib,E]
    have :=  (div_lt_iff₀ mp).mp (by linarith : (∑ i,V (x i))/(m:ℝ)<a-e)
    linarith

end MathlibExt.Complexity
