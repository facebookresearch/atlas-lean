/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A diagonal filter minimizes noise variance under a uniform ellipsoidal bias bound.**
Work on any finite band of Walsh coefficients with positive semiaxes $w_S$ and multipliers
$r^{|S|}$ for $r>0$. The observations have means $r^{|S|}c_S$ and pairwise uncorrelated errors
of positive variances $v_S$.
For ellipsoid radius one and allowed bias norm $t\ge0$, the unique minimum-variance linear
estimator scales observation $S$ by $\max(0,1-t/w_S)/r^{|S|}$. Competitors can mix labels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the attenuation of each Walsh coefficient
under cube noise. The least noise variance over all real linear estimators at a fixed worst-case
bias budget on an ellipsoid of coefficients, including nondiagonal estimators, is proved here. -/
theorem walsh_ellipsoid_bias_filter {n : ℕ} (B : Finset (Finset (Fin n)))
    (w v : B → ℝ) (weight : ∀ i, 0 < w i) (variance : ∀ i, 0 < v i)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    let a := fun i : B => r^(i.val.card)
    let d := fun i : B => max 0 (1-t/w i)/a i
    let H := fun i j : B => if i=j then d i else 0
    let fit := fun (L : B → B → ℝ) => ∀ c : B → ℝ, (∑ i,(c i/w i)^2) ≤ 1 →
      (∑ i,((∑ j,L i j*(a j*c j))-c i)^2) ≤ t^2
    let V := fun (L : B → B → ℝ) => ∑ i,∑ j,v j*(L i j)^2
    fit H ∧ ∀ L,fit L → V H ≤ V L ∧ (V H=V L ↔ H=L) := by
  classical
  intro a d H fit V
  have ap i : 0<a i := pow_pos hr _
  have dp i : 0≤d i := div_nonneg (le_max_left ..) (ap _).le
  have diag i : d i*a i=max 0 (1-t/w i) := div_mul_cancel₀ _ (ap _).ne'
  have bias i : |d i*a i-1| *w i≤t := by
    rw [diag]; by_cases cap : 0≤1-t/w i
    · rw [max_eq_right cap]; have eq : 1-t/w i-1= -(t/w i) := by ring
      rw [eq,abs_neg,abs_of_nonneg (div_nonneg ht (weight i).le),div_mul_cancel₀ _ (weight i).ne']
    · rw [max_eq_left (le_of_not_ge cap)]; simp
      have g : 1≤t/w i := by linarith only [lt_of_not_ge cap]
      simpa using (le_div_iff₀ (weight i)).mp g
  have fits : fit H := by
    intro c ok
    have coord i : ((∑ j,H i j*(a j*c j))-c i)^2 ≤ t^2*(c i/w i)^2 := by
      have eq : (∑ j,H i j*(a j*c j))-c i=(d i*a i-1)*c i := by simp [H,ite_mul]; ring
      rw [eq,←mul_pow]; apply sq_le_sq.mpr
      have b := mul_le_mul_of_nonneg_right (bias i) (abs_nonneg (c i/w i))
      rw [abs_div,abs_of_pos (weight i)] at b
      have e : |d i*a i-1| *w i*(|c i|/w i)=|(d i*a i-1)*c i| := by
        rw [abs_mul]; field_simp [(weight i).ne']
      rw [e] at b; rw [abs_mul t,abs_of_nonneg ht,abs_div,abs_of_pos (weight i)]; exact b
    exact (sum_le_sum (fun i _ => coord i)).trans (by
      rw [←mul_sum]; nlinarith only [mul_le_mul_of_nonneg_left ok (sq_nonneg t)])
  refine ⟨fits,?_⟩; intro L ok
  have lim i : |(L i i*a i-1)*w i|≤t := by
    let c := fun j => if j=i then w i else 0
    have elem : (∑ j,(c j/w j)^2)≤1 := by
      simp [c,ite_div,apply_ite (fun x : ℝ => x^2), (weight i).ne']
    have s := (single_le_sum (fun j _ => sq_nonneg ((∑ k,L j k*(a k*c k))-c j)) (mem_univ i))
        |>.trans (ok c elem)
    have eq : (∑ k,L i k*(a k*c k))-c i=(L i i*a i-1)*w i := by simp [c,mul_ite]; ring
    rw [eq] at s; exact (((sq_le_sq.mp s).trans_eq (abs_of_nonneg ht)))
  have ld i : d i=0 ∨ d i≤L i i := by
    by_cases cap : 0≤1-t/w i
    · right; dsimp only [d]; rw [max_eq_right cap,div_le_iff₀ (ap i)]
      have le := (abs_le.mp (lim i)).1; have tm := div_mul_cancel₀ t (weight i).ne'
      apply (le_of_mul_le_mul_right _ (weight i)); nlinarith only [le,tm]
    · left; simp [d,max_eq_left (le_of_not_ge cap)]
  have entry i j : v j*(H i j)^2≤v j*(L i j)^2 := by
    apply mul_le_mul_of_nonneg_left _ (variance _).le; by_cases same : i=j
    · subst j; simp only [H,ite_true]; rcases ld i with z|le
      · rw [z]; exact (by simpa using sq_nonneg (L i i))
      · exact pow_le_pow_left₀ (dp i) le 2
    · simp [H,same,sq_nonneg]
  refine ⟨sum_le_sum (fun i _ => sum_le_sum fun j _ => entry i j),⟨?_,fun e => congrArg V e⟩⟩
  intro eq; have rows i : (∑ j,v j*(H i j)^2)=∑ j,v j*(L i j)^2 :=
    (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum fun j _ => entry i j)).mp eq i (mem_univ _)
  funext i j
  have same := (sum_eq_sum_iff_of_le (fun j _ => entry i j)).mp (rows i) j (mem_univ _)
  have sqeq := mul_left_cancel₀ (variance j).ne' same
  by_cases ij : i=j
  · subst j; simp only [H,ite_true] at sqeq ⊢; rcases ld i with z|le
    · rw [z] at sqeq ⊢; nlinarith only [sqeq]
    · exact (sq_eq_sq₀ (dp i) ((dp i).trans le)).mp sqeq
  · simp only [H,ite_eq_right ij] at sqeq ⊢; nlinarith only [sqeq]

end BooleanCube
