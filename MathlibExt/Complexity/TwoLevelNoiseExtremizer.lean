/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset Set Filter
open scoped Topology

private lemma noThree {t A B D : ℝ} (ht : 0 < t) (ht' : t < 1) (hD : 0 < D)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (ea : D * a ^ t = A * a + B) (eb : D * b ^ t = A * b + B)
    (ec : D * c ^ t = A * c + B) : False := by
  let l := (c-b)/(c-a); let m := (b-a)/(c-a); have p := sub_pos.mpr (hab.trans hbc)
  have lpos : 0<l := div_pos (sub_pos.mpr hbc) p
  have mpos : 0<m := div_pos (sub_pos.mpr hab) p
  have sum : l+m=1 := by dsimp [l,m]; field_simp; ring
  have mix : l*a+m*c=b := by dsimp [l,m]; field_simp; ring
  have strict := (strictConcaveOn_rpow ht ht').2 (show a∈Ici (0:ℝ) from ha)
    (show c∈Ici (0:ℝ) from ha.trans (hab.trans hbc).le) (hab.trans hbc).ne lpos mpos sum
  simp only [smul_eq_mul,mix] at strict
  nlinarith only [mul_lt_mul_of_pos_left strict hD,congrArg (l*·) ea,congrArg (m*·) ec,eb,
    congrArg (A*·) mix,congrArg (B*·) sum]

/-- **A sharp finite-alphabet noisy norm optimizer has one sign and at most two levels.**
Give each input atom positive mass. For $1<p<2$ normalize the score by $\mathbb E|f|^p=1$.
At $0<r<1$, suppose $f$ globally maximizes the squared noisy second norm divided by
$(\mathbb E|f|^p)^{2/p}$, stated homogeneously so zero competitors are included. Then its
values have a common sign, and no three strictly ordered magnitudes occur. This is a
necessary condition on any optimizer, not an assumption that an optimizer is unique.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.19(c–g), pp. 317–318, which asks to reduce the extremal
problem to one sign and then two values via stationarity. The range bound is proved here for a
nonzero extremizer of the equivalent homogeneous finite-law quotient. Existence and the dual
maximization statement of part (h) are not claimed. -/
theorem two_level_noise_extremizer {I : Type*} [Fintype I] (w f : I → ℝ) (hw : ∀ i, 0 < w i)
    (total : ∑ i, w i = 1) {p r : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let mean := fun g : I → ℝ => ∑ i, w i*g i
    let P := fun g : I → ℝ => ∑ i, w i*|g i|^p
    let Q := fun g : I → ℝ => r^2*(∑ i,w i*g i^2) + (1-r^2)*(mean g)^2
    P f = 1 → (∀ g, Q g ≤ Q f * P g ^ (2/p)) →
      ((∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0)) ∧
        ∀ i j k, |f i| < |f j| → |f j| < |f k| → False := by
  classical
  intro mean P Q norm best; let u i := |f i|; let μ := mean u
  have pp := hp.1; have p0 : 0<p := by linarith
  have rp := hr.1; have rr : 0<1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith : 0<1+r)]
  have pu : P u=1 := by simpa [P,u] using norm
  have qpos : 0<Q f := by
    have h := best (fun _ => 1); simp [Q,mean,P,total] at h; linarith
  have absmean : |mean f| ≤ μ := by
    dsimp [mean,μ,u]
    simpa only [abs_mul,abs_of_pos (hw _)] using
      abs_sum_le_sum_abs (fun i => w i*f i) univ
  have sqmean : μ^2=(mean f)^2 := by
    have h := best u; rw [pu,one_rpow,mul_one] at h
    have e : (∑ i,w i*u i^2)=∑ i,w i*f i^2 := by simp [u]
    dsimp only [Q] at h; rw [e] at h; change _+ (1-r^2)*μ^2 ≤ _ at h
    have lo := pow_le_pow_left₀ (abs_nonneg _) absmean 2; rw [sq_abs] at lo
    exact le_antisymm ((mul_le_mul_iff_right₀ rr).mp (le_of_add_le_add_left h)) lo
  have mm : μ=|mean f| := by nlinarith [sq_abs (mean f),abs_nonneg (mean f)]
  have sign : (∀ i, 0≤f i) ∨ ∀ i,f i≤0 := by
    rcases le_total 0 (mean f) with pos|neg
    · left; rw [abs_of_nonneg pos] at mm
      have eq : (∑ i,w i*(u i-f i))=0 := by
        simp_rw [mul_sub,sum_sub_distrib]; exact sub_eq_zero.mpr mm
      intro i
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (hw i).le (sub_nonneg.mpr (le_abs_self _)))).mp eq i (mem_univ _)
      exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (hw i).ne'))
    · right; rw [abs_of_nonpos neg] at mm
      have eq : (∑ i,w i*(u i+f i))=0 := by
        simp_rw [mul_add,sum_add_distrib]; change μ+mean f=0; linarith
      intro i
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (hw i).le (by dsimp [u]; linarith [neg_abs_le (f i)]))).mp eq i (mem_univ _)
      have e := (mul_eq_zero.mp z).resolve_left (hw i).ne'
      change |f i|+f i=0 at e; linarith [abs_nonneg (f i)]
  have qu : Q u=Q f := by dsimp only [Q]; rw [← sqmean]; simp [u,μ]
  have stationary i : Q f*(u i)^(p-1)=r^2*u i+(1-r^2)*μ := by
    let v t := fun j => if j=i then u i+t else u j
    have at0 : v 0=u := by funext j; by_cases h : j=i <;> simp [v,h]
    have pieces (g : ℝ → ℝ) t : (∑ j,w j*g (v t j))=w i*g (u i+t)+∑ j∈univ.erase i,w j*g (u j) := by
      rw [← add_sum_erase univ _ (mem_univ i)]; congr 1; · simp [v]
      exact sum_congr rfl fun j hj => by simp [v,(mem_erase.mp hj).1]
    have idD : HasDerivAt (fun t : ℝ => u i+t) 1 0 := (hasDerivAt_id 0).const_add _
    have dP : HasDerivAt (fun t => P (v t)) (w i*(p*|u i|^(p-2)*u i)) 0 := by
      dsimp only [P]; simp_rw [pieces (fun a => |a|^p)]
      simpa using ((((hasDerivAt_abs_rpow (u i+0) pp).comp 0 idD).const_mul (w i)).add_const
        (∑ j∈univ.erase i,w j*|u j|^p))
    have dM : HasDerivAt (fun t => mean (v t)) (w i) 0 := by
      have e t : mean (v t) = w i*(u i+t)+∑ j∈univ.erase i,w j*u j := pieces id t
      simp_rw [e]; simpa using ((idD.const_mul (w i)).add_const (∑ j∈univ.erase i,w j*u j))
    have dV : HasDerivAt (fun t => ∑ j,w j*(v t j)^2) (w i*(2*u i)) 0 := by
      simp_rw [pieces (fun a => a^2)]
      simpa using (((idD.fun_pow 2).const_mul (w i)).add_const (∑ j∈univ.erase i,w j*(u j)^2))
    have dQ := (dV.const_mul (r^2)).add ((dM.fun_pow 2).const_mul (1-r^2))
    have dR := (dP.rpow_const (p := 2/p) (Or.inl (by rw [at0,pu]; norm_num))).const_mul (Q f)
    let loss (t : ℝ) := Q f*P (v t)^(2/p)-Q (v t)
    have localmin : IsLocalMin loss 0 := by
      apply IsMinOn.isLocalMin (s := univ) _ univ_mem
      intro t _; change loss 0 ≤ loss t; dsimp only [loss]; rw [at0,pu,one_rpow,mul_one,qu,sub_self]
      exact sub_nonneg.mpr (best _)
    have z := localmin.deriv_eq_zero
    have der := (dR.sub dQ).deriv
    change deriv loss 0 = _ at der; rw [der] at z
    simp only [at0,pu,one_rpow,mul_one,pow_one, Nat.reduceSub,Nat.cast_ofNat] at z
    have power : |u i|^(p-2)*u i=u i^(p-1) := by
      rw [abs_of_nonneg (abs_nonneg _), ← rpow_add_one' (abs_nonneg _) (by linarith : p-2+1≠0)]
      congr 1; ring
    change _=0 at z; field_simp [p0.ne'] at z
    have e := (mul_eq_zero.mp z).resolve_left (mul_pos (hw i) (by norm_num : (0:ℝ)<2)).ne'
    dsimp only [μ]; rw [← power]; linarith only [e]
  refine ⟨sign,fun i j k hi hj => noThree (sub_pos.mpr pp) (by linarith [hp.2]) qpos
    (abs_nonneg (f i)) hi hj
    (stationary i) (stationary j) (stationary k)⟩

end MathlibExt.Complexity
