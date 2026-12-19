/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open ProbabilityTheory Real Finset Set
open scoped BigOperators

/-- **Inverse error bounds for Gaussian threshold readings pooled in two separated bands.**
Within each of two disjoint ordered threshold intervals, take a probability-weighted
average of standard normal cdf values at affine functions of the threshold. Compare
two affine standardizations. Suppose all their sampled arguments have magnitude at
most $R$. Writing $m$ for the standard normal density at $R$, the slope discrepancy
is at most the sum of the two absolute reading errors divided by the product of $m$ and
the band gap. The first band then bounds the intercept discrepancy. Exact readings identify
both coefficients, hence the mean and positive scale for Gaussian data. No individual
threshold probability need be available to the observer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard Gaussian distribution
function and density. The quantitative inverse for two bands of coarsened readings is proved
here. -/
theorem gaussian_band_readout_inverse {I : Type*} [Fintype I] (x w : Bool → I → ℝ)
    (nw : ∀ j i, 0 ≤ w j i) (total : ∀ j, (∑ i, w j i) = 1) (l u : Bool → ℝ)
    (band : ∀ j i, x j i ∈ Icc (l j) (u j)) (sep : u false < l true)
    (a b A B R : ℝ) (arg : ∀ j i, |a + b * x j i| ≤ R ∧ |A + B * x j i| ≤ R) :
    let G := fun c d j => ∑ i,w j i*cdf (gaussianReal 0 1) (c+d*x j i)
    let e := fun j => |G a b j-G A B j|
    let m := gaussianPDFReal 0 1 R
    let gap := l true-u false
    |b-B|≤(e false+e true)/(m*gap) ∧
      |a-A|≤e false/m+max |l false| |u false| *|b-B| ∧
      ((∀ j,G a b j=G A B j) ↔ a=A ∧ b=B) := by
  classical
  intro G e m gap
  let Φ := cdf (gaussianReal 0 1); let φ := gaussianPDFReal 0 1
  have pm : 0<m := gaussianPDFReal_pos _ _ _ one_ne_zero
  have pg : 0<gap := sub_pos.mpr sep
  have floor' z (hz : |z|≤R) : m≤φ z := by
    simp only [m,φ,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
    have h := mul_nonneg (sub_nonneg.mpr hz) (add_nonneg ((abs_nonneg _).trans hz) (abs_nonneg z))
    nlinarith only [sq_abs z,h]
  have mean v y (hv : |v|≤R) (hy : |y|≤R) : ∃ s,m≤s ∧ Φ v-Φ y=s*(v-y) := by
    have forw r t (lt : r<t) (hr : |r|≤R) (ht : |t|≤R) : ∃ s,m≤s ∧ Φ t-Φ r=s*(t-r) := by
      obtain ⟨z,hz,d⟩ := exists_deriv_eq_slope (fun v => Φ v) lt
        (fun v _ => (hasDerivAt_stdNormal_cdf v).continuousAt.continuousWithinAt)
        (fun v _ => (hasDerivAt_stdNormal_cdf v).differentiableAt.differentiableWithinAt)
      rw [(hasDerivAt_stdNormal_cdf z).deriv] at d
      refine ⟨φ z,floor' _ (abs_le.mpr ⟨(abs_le.mp hr).1.trans hz.1.le,
        hz.2.le.trans (abs_le.mp ht).2⟩),?_⟩
      exact ((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp d).symm
    rcases lt_trichotomy v y with h|h|h
    · obtain ⟨s,ms,eq⟩ := forw _ _ h hv hy; exact ⟨s,ms,by linarith only [eq]⟩
    · exact ⟨m,le_rfl,by rw [h]; simp⟩
    · exact forw _ _ h hy hv
  choose s low chord using fun j i => mean _ _ (arg j i).1 (arg j i).2
  let W := fun j i => w j i*s j i; let H := fun j => ∑ i,W j i
  have nn j i : 0≤W j i := mul_nonneg (nw ..) (pm.le.trans (low j i))
  have mh j : m≤H j := by
    have z := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (low j i) (nw j i))
    rwa [←sum_mul,total,one_mul] at z
  let v := fun j => (∑ i,W j i*x j i)/H j
  have vband j : v j∈Icc (l j) (u j) := by
    have p := pm.trans_le (mh j); constructor
    · apply (le_div_iff₀ p).mpr; dsimp only [H]; rw [mul_sum]; apply sum_le_sum
      intro i _; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (band j i).1 (nn j i)
    · apply (div_le_iff₀ p).mpr; dsimp only [H]; rw [mul_sum]; apply sum_le_sum
      intro i _; rw [mul_comm (u j)]; exact mul_le_mul_of_nonneg_left (band j i).2 (nn j i)
  have diff j : G a b j-G A B j=H j*((a-A)+(b-B)*v j) := by
    have nz := (pm.trans_le (mh j)).ne'; dsimp only [G]; rw [←sum_sub_distrib]
    have cell i : w j i*Φ (a+b*x j i)-w j i*Φ (A+B*x j i)=
        W j i*(a-A)+(b-B)*(W j i*x j i) := by rw [←mul_sub,chord]; dsimp only [W]; ring
    rw [sum_congr rfl (fun i _ => cell i),sum_add_distrib,←sum_mul,←mul_sum]; dsimp only [v]
    change H j*(a-A)+(b-B)*_=H j*((a-A)+(b-B)*(_/H j)); field_simp
  let D := fun j => (a-A)+(b-B)*v j
  have bound j : m*|D j|≤e j := by
    dsimp only [e]; rw [diff,abs_mul,abs_of_pos (pm.trans_le (mh j))]
    exact mul_le_mul_of_nonneg_right (mh _) (abs_nonneg _)
  have dist : gap≤v true-v false := by linarith only [(vband false).2,(vband true).1]
  have slope : |b-B|≤(e false+e true)/(m*gap) := by
    apply (le_div_iff₀ (mul_pos pm pg)).mpr
    have scale : |b-B| *(v true-v false)=|D true-D false| := by
      rw [show D true-D false=(b-B)*(v true-v false) by dsimp [D]; ring,
        abs_mul,abs_of_pos (pg.trans_le dist)]
    have z := mul_le_mul_of_nonneg_left dist (abs_nonneg (b-B)); rw [scale] at z
    nlinarith only [mul_le_mul_of_nonneg_left (z.trans (abs_sub ..)) pm.le,bound false,bound true]
  have intercept : |a-A|≤e false/m+max |l false| |u false| *|b-B| := by
    have z : |D false|≤e false/m := (le_div_iff₀ pm).mpr (by linarith only [bound false])
    have av : |v false|≤max |l false| |u false| := abs_le.mpr ⟨by
      linarith only [(vband false).1,neg_abs_le (l false),le_max_left |l false| |u false|],by
      linarith only [(vband false).2,le_abs_self (u false),le_max_right |l false| |u false|]⟩
    have tr := abs_sub (D false) ((b-B)*v false)
    rw [show D false-(b-B)*v false=a-A by dsimp [D]; ring,abs_mul] at tr
    linarith only [tr,z,mul_le_mul_of_nonneg_left av (abs_nonneg (b-B))]
  refine ⟨slope,intercept,⟨?_,?_⟩⟩
  · intro eq; have zero j : e j=0 := by simp [e,eq]
    rw [zero,zero,add_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at slope
    rw [slope,sub_self,abs_zero,mul_zero,zero,zero_div,add_zero,abs_nonpos_iff,
      sub_eq_zero] at intercept
    exact ⟨intercept,slope⟩
  · rintro ⟨rfl,rfl⟩ j; rfl

end MathlibExt.Probability
