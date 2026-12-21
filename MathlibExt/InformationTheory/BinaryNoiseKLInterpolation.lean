/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import MathlibExt.InformationTheory.ChernoffInformation

open Set MeasureTheory
open MathlibExt.InformationTheory (bernoulliKL)

namespace InformationTheory

noncomputable section

private def seg (a b u : ℝ) : ℝ := a + u * (b-a)

private def kernel (a b x u : ℝ) : ℝ :=
  u * (b-a)^2 * (x / (1 - (seg a b u)^2 * x))

-- Retention s, signed input bias a, signed reference bias b.
private def phi (s a b : ℝ) : ℝ :=
  ((1+s*a)/2) * (Real.log (1+s*a) - Real.log (1+s*b)) +
  ((1-s*a)/2) * (Real.log (1-s*a) - Real.log (1-s*b))

private lemma seg_abs {a b u : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : |seg a b u| < 1 := by
  obtain ⟨ha₀, ha₁⟩ := abs_lt.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_lt.mp hb
  unfold seg
  apply abs_lt.mpr
  rcases le_total a b with hab | hba
  · have h₀ := mul_nonneg hu.1 (sub_nonneg.mpr hab)
    have h₁ := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hab)
    constructor <;> nlinarith only [ha₀, hb₁, h₀, h₁]
  · have h₀ := mul_nonneg hu.1 (sub_nonneg.mpr hba)
    have h₁ := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hba)
    constructor <;> nlinarith only [hb₀, ha₁, h₀, h₁]

private lemma positive_parts {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hv : |v| < 1) : 0 < 1+s*v ∧ 0 < 1-s*v := by
  have h : |s*v| < 1 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) hs.2).trans_lt hv
  obtain ⟨h₀, h₁⟩ := abs_lt.mp h
  constructor <;> linarith

private lemma denom_pos {x v : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hv : |v| < 1) : 0 < 1-v^2*x := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hv
  have hstrict := mul_pos (sub_pos.mpr h₁) (show 0 < 1+v by linarith)
  have hweak := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hx.2)
  nlinarith only [hstrict, hweak]

private lemma kernel_int {a b x : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (kernel a b x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold kernel
  apply ContinuousOn.mul
  · fun_prop
  · apply ContinuousOn.div continuousOn_const
    · unfold seg
      fun_prop
    · exact fun u hu => (denom_pos hx (seg_abs ha hb hu)).ne'

private lemma bern_eq_phi {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : |a| < 1) (hb : |b| < 1) :
    bernoulliKL ((1+s*a)/2) ((1+s*b)/2) = phi s a b := by
  have A := positive_parts hs ha
  have B := positive_parts hs hb
  have cancel (v w : ℝ) : (v/2)/(w/2) = v/w := by
    by_cases hw : w = 0
    · simp [hw]
    · field_simp [hw]
  unfold bernoulliKL phi
  rw [show 1-(1+s*a)/2 = (1-s*a)/2 by ring,
      show 1-(1+s*b)/2 = (1-s*b)/2 by ring,
      cancel, cancel, Real.log_div A.1.ne' B.1.ne',
      Real.log_div A.2.ne' B.2.ne']

private lemma along_deriv {s a b u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : |a| < 1) (hb : |b| < 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => phi s a (seg a b t)) (kernel a b (s^2) u) u := by
  have hv : HasDerivAt (seg a b) (b-a) u := by
    unfold seg
    convert ((hasDerivAt_id u).mul_const (b-a)).const_add a using 1 <;> simp
  have hplus : HasDerivAt (fun t => 1+s*seg a b t) (s*(b-a)) u := by
    simpa using (hv.const_mul s).const_add 1
  have hminus : HasDerivAt (fun t => 1-s*seg a b t) (-(s*(b-a))) u := by
    convert (hasDerivAt_const u (1:ℝ)).sub (hv.const_mul s) using 1; simp
  obtain ⟨hp, hm⟩ := positive_parts hs (seg_abs ha hb hu)
  have hp' := ((hasDerivAt_const u (Real.log (1+s*a))).sub
    (hplus.log hp.ne')).const_mul ((1+s*a)/2)
  have hm' := ((hasDerivAt_const u (Real.log (1-s*a))).sub
    (hminus.log hm.ne')).const_mul ((1-s*a)/2)
  apply (hp'.add hm').congr_deriv
  have hfac : 1-(seg a b u)^2*s^2 =
      (1+s*seg a b u)*(1-s*seg a b u) := by ring
  unfold kernel
  rw [hfac]
  field_simp [hp.ne', hm.ne']; unfold seg; ring

private lemma integral_rep {a b x : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    bernoulliKL ((1+Real.sqrt x*a)/2) ((1+Real.sqrt x*b)/2) =
      ∫ u in (0:ℝ)..1, kernel a b x u := by
  have hs : Real.sqrt x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt hx.2⟩
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => phi (Real.sqrt x) a (seg a b t))
        (kernel a b x u) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simpa only [Real.sq_sqrt hx.1] using along_deriv hs ha hb hu
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (kernel_int ha hb hx)
  have he₀ : seg a b 0 = a := by simp [seg]
  have he₁ : seg a b 1 = b := by unfold seg; ring
  have hself : phi (Real.sqrt x) a a = 0 := by simp [phi]
  rw [bern_eq_phi hs ha hb]
  simpa only [he₀, he₁, hself, sub_zero] using hFTC.symm

-- Exact chord gap for the rational factor. All three denominators are
-- positive, including when a noise level is an endpoint.
private lemma frac_chord {c x y l r : ℝ} (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l + r = 1)
    (hx : 0 < 1 - c * x) (hy : 0 < 1 - c * y)
    (hm : 0 < 1 - c * (l * x + r * y)) :
    (l*x+r*y)/(1-c*(l*x+r*y)) ≤
      l*(x/(1-c*x)) + r*(y/(1-c*y)) := by
  have hid :
      l*(x/(1-c*x)) + r*(y/(1-c*y)) - (l*x+r*y)/(1-c*(l*x+r*y)) =
        c*l*r*(x-y)^2 / ((1-c*x)*(1-c*y)*(1-c*(l*x+r*y))) := by
    have he : r = 1-l := by linarith only [hs]
    let A := 1-c*x
    let B := 1-c*y
    let C := 1-c*(l*x+r*y)
    change l*(x/A)+r*(y/B)-(l*x+r*y)/C = c*l*r*(x-y)^2/(A*B*C)
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm.ne')]
    have cx : x/A*A=x := div_mul_cancel₀ _ hx.ne'
    have cy : y/B*B=y := div_mul_cancel₀ _ hy.ne'
    have cz : (l*x+r*y)/C*C=l*x+r*y := div_mul_cancel₀ _ hm.ne'
    calc _ = l*((x/A)*A)*B*C+r*((y/B)*B)*A*C-(((l*x+r*y)/C)*C)*A*B := by ring
         _ = _ := by rw [cx,cy,cz]; dsimp only [A,B,C]; rw [he]; ring
  have hnon : 0 ≤ c*l*r*(x-y)^2 /
      ((1-c*x)*(1-c*y)*(1-c*(l*x+r*y))) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc hl) hr) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hx.le hy.le) hm.le)
  linarith only [hid, hnon]

/-- **Binary relative entropy is convex in squared channel retention (interior inputs).**
Take Bernoulli sources with probabilities $0<p,q<1$. At squared retention
$x\in[0,1]$, the same binary symmetric channel changes these probabilities
to $(1+\sqrt{x}(2p-1))/2$ and $(1+\sqrt{x}(2q-1))/2$. The relative entropy
in nats of the first output from the second is convex as a function of $x$ on $[0,1]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.64(b), p. 191, asks to prove convexity in squared
retention. This is the interior case of that exercise, an auxiliary result: both input
probabilities lie strictly between zero and one, and every $x$ in the closed interval
$[0,1]$ is included. Deterministic inputs, which the exercise also covers, are not treated.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_noise_kl_interpolation {p q : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x =>
      bernoulliKL ((1+Real.sqrt x*(2*p-1))/2) ((1+Real.sqrt x*(2*q-1))/2)) := by
  let a := 2*p-1
  let b := 2*q-1
  have ha : |a| < 1 := by
    dsimp only [a]
    exact abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hb : |b| < 1 := by
    dsimp only [b]
    exact abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy l r hl hr hs
  let m := l*x+r*y
  have hm : m ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg hl hx.1) (mul_nonneg hr hy.1)
    · dsimp only [m]
      linarith only [mul_le_mul_of_nonneg_left hx.2 hl,
        mul_le_mul_of_nonneg_left hy.2 hr, hs]
  change bernoulliKL ((1+Real.sqrt m*a)/2) ((1+Real.sqrt m*b)/2) ≤
    l * bernoulliKL ((1+Real.sqrt x*a)/2) ((1+Real.sqrt x*b)/2) +
    r * bernoulliKL ((1+Real.sqrt y*a)/2) ((1+Real.sqrt y*b)/2)
  rw [integral_rep ha hb hm, integral_rep ha hb hx, integral_rep ha hb hy]
  have hiₓ := (kernel_int ha hb hx).const_mul l
  have hiᵧ := (kernel_int ha hb hy).const_mul r
  calc
    _ ≤ ∫ u in (0:ℝ)..1, l * kernel a b x u + r * kernel a b y u := by
      apply intervalIntegral.integral_mono_on zero_le_one (kernel_int ha hb hm)
        (hiₓ.add hiᵧ)
      intro u hu
      have hv := seg_abs ha hb hu
      have hf := frac_chord (sq_nonneg (seg a b u)) hl hr hs
        (denom_pos hx hv) (denom_pos hy hv) (denom_pos hm hv)
      calc
        kernel a b m u ≤ (u*(b-a)^2) *
            (l*(x/(1-(seg a b u)^2*x)) + r*(y/(1-(seg a b u)^2*y))) :=
          mul_le_mul_of_nonneg_left hf (mul_nonneg hu.1 (sq_nonneg _))
        _ = _ := by unfold kernel; ring
    _ = _ := by
      rw [intervalIntegral.integral_add hiₓ hiᵧ,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end
end InformationTheory
