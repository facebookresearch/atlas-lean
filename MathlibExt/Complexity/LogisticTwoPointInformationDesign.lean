/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

private lemma tangent {c : ℝ} (pc : 0 < c) (root : c * sinh c = 1 + cosh c) (x : ℝ) :
    let H := fun x : ℝ => 1+cosh x-(1+cosh c)/2*(1+x^2/c^2)
    0≤H x ∧ (H x=0 ↔ |x|=c) := by
  intro H
  let V := fun t : ℝ => t*cosh t-sinh t
  have vd t : HasDerivAt V (t*sinh t) t := by
    apply (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv; simp
  have vm : StrictMonoOn V (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (vd
      t).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Ici] at ht; rw [(vd t).deriv]; exact mul_pos ht (sinh_pos_iff.mpr ht)
  have ratio : StrictMonoOn (fun t : ℝ => sinh t/t) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t ht => (continuous_sinh.continuousAt.div
      continuousAt_id ht.ne').continuousWithinAt)
    intro t ht; rw [interior_Ioi] at ht; have d := (hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne'
    rw [d.deriv]; have pos := vm (show (0:ℝ)∈Set.Ici 0 from le_rfl) ht.le ht
    simp only [V,zero_mul,sinh_zero,sub_zero,sub_pos] at pos
    exact div_pos (by dsimp only [id_eq]; linarith only [pos]) (sq_pos_of_pos ht)
  have hd t : HasDerivAt H (sinh t-t*(sinh c/c)) t := by
    apply (((hasDerivAt_cosh t).const_add 1).sub (((((hasDerivAt_id t).pow 2).div_const
      (c^2)).const_add 1).const_mul ((1+cosh c)/2))).congr_deriv
    simp only [id_eq,Nat.cast_ofNat,mul_one]; field_simp [pc.ne']; linear_combination t*root
  have below : StrictAntiOn H (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun t _ => (hd
      t).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Icc] at ht; rw [(hd t).deriv]
    have h := (div_lt_iff₀ ht.1).mp (ratio ht.1 pc ht.2); linarith only [h]
  have above : StrictMonoOn H (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (hd
      t).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Ici] at ht; rw [(hd t).deriv]
    have h := (lt_div_iff₀ (pc.trans ht)).mp (ratio pc (pc.trans ht) ht); linarith only [h]
  have hc : H c=0 := by dsimp only [H]; field_simp; ring
  have symm : H |x|=H x := by rcases abs_cases x with h|h <;> simp [H,h.1]
  rw [←symm]; rcases lt_trichotomy |x| c with l|e|r
  · have h := below ⟨abs_nonneg _,l.le⟩ ⟨pc.le,le_rfl⟩ l; rw [hc] at h; simp [h.le,h.ne',l.ne]
  · simp [e,hc]
  · have h := above le_rfl r.le r; rw [hc] at h; simp [h.le,h.ne',r.ne']

/-- **Two opposite sites uniquely maximize local logistic information.**
For the intercept and slope of a binary logistic regression at standardized predictor $x$,
write $w(x)=1/(2+2\cosh x)$ for its variance weight. There is a positive $c$ satisfying
$c\tanh(c/2)=1$. Among finite design laws the largest information determinant is
$c^2w(c)^2$. Equality requires support on $\{-c,c\}$ and mean zero, equivalently half
the mass at each site. Repeated predictor values and zero design masses are permitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces the product law on a finite
probability space with positive masses. The local logistic information design theorem is proved
here. -/
theorem logistic_two_point_information_design :
    let w := fun t : ℝ => 1/(2*(1+cosh t))
    ∃ c>0,c*tanh (c/2)=1 ∧ ∀ {I : Type} [Fintype I] (p x : I → ℝ),
      (∀ i,0≤p i) → (∑ i,p i)=1 →
      let A := ∑ i,p i*w (x i); let B := ∑ i,p i*w (x i)*x i; let C := ∑ i,p i*w (x i)*(x i)^2
      A*C-B^2≤c^2*w c^2 ∧ (A*C-B^2=c^2*w c^2 ↔ (∀ i,0<p i → |x i|=c) ∧ (∑ i,p i*x i)=0) := by
  intro w; let F := fun x : ℝ => (x-1)*exp x-(x+1)
  have low : F 1≤0 := by norm_num [F]
  have high : 0≤F 2 := by dsimp only [F]; have e := add_one_le_exp (2:ℝ); linarith only [e]
  obtain ⟨c,mem,zero⟩ := intermediate_value_Icc (show (1:ℝ)≤2 by norm_num) (show Continuous F
    by dsimp [F]; fun_prop).continuousOn ⟨low,high⟩
  have pc : 0<c := zero_lt_one.trans_le mem.1; change (c-1)*exp c-(c+1)=0 at zero
  have root : c*sinh c=1+cosh c := by
    rw [sinh_eq,cosh_eq,exp_neg]; field_simp; nlinarith only [zero,congrArg (fun u => exp c*u) zero]
  have half : c*tanh (c/2)=1 := by
    rw [tanh_eq]; have den := add_pos (exp_pos (c/2)) (exp_pos (-(c/2)))
    field_simp [den.ne']; apply mul_right_cancel₀ (exp_pos (c/2)).ne'
    have u : exp (c/2)*exp (c/2)=exp c := by rw [←exp_add]; congr 1; ring
    have v : exp (-(c/2))*exp (c/2)=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
    linear_combination c*u-c*v+zero-u-v
  refine ⟨c,pc,half,?_⟩; intro I _ p x np one A B C
  have wp t : 0<w t := one_div_pos.mpr (mul_pos two_pos (by linarith only [cosh_pos t]))
  let s := fun t => w t*(1+t^2/c^2)
  have cell t : s t≤2*w c ∧ (s t=2*w c ↔ |t|=c) := by
    have den t : 0<1+cosh t := by linarith only [cosh_pos t]
    have eq : 2*w c-s t=(1+cosh t-(1+cosh c)/2*(1+t^2/c^2))/((1+cosh t)*(1+cosh c)) := by
      dsimp only [s,w]; field_simp [(den t).ne',(den c).ne',pc.ne']
    have h := tangent pc root t; have pd := mul_pos (den t) (den c)
    refine ⟨sub_nonneg.mp (eq ▸ div_nonneg h.1 pd.le),?_⟩
    rw [←sub_eq_zero,←neg_sub,neg_eq_zero,eq,div_eq_zero_iff]; simp only [pd.ne',or_false]
    exact h.2
  let v := C/c^2
  have vpos : 0≤v := div_nonneg (sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (np i) (wp _).le)
    (sq_nonneg _))) (sq_nonneg _)
  have apos : 0≤A := sum_nonneg (fun i _ => mul_nonneg (np i) (wp _).le)
  have total : (∑ i,p i*s (x i))=A+v := by
    have term i : p i*s (x i)=p i*w (x i)+(p i*w (x i)*(x i)^2)/c^2 := by dsimp [s]; ring
    simp_rw [term,sum_add_distrib,←sum_div]; rfl
  have bound := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (cell (x i)).1 (np i))
  rw [total,←sum_mul,one,one_mul] at bound
  have cap : A*v≤w c^2 := by
    nlinarith only [sq_nonneg (A-v),mul_self_le_mul_self (add_nonneg apos vpos) bound]
  have id : C=v*c^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 pc.ne')).symm
  have top := mul_le_mul_of_nonneg_right cap (sq_nonneg c)
  have le : A*C-B^2≤c^2*w c^2 := by rw [id]; nlinarith only [top,sq_nonneg B]
  refine ⟨le,?_⟩; constructor
  · intro eq; rw [id] at eq; have bz : B=0 := by nlinarith only [eq,top,sq_nonneg B]
    have eqv : A*v=w c^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 pc.ne'); rw [bz] at eq; linarith only [eq]
    have same : A+v=2*w c := by
      apply le_antisymm bound; by_contra! l
      have pos : 0<2*w c+(A+v) := by linarith only [wp c,apos,vpos]
      nlinarith only [eqv,sq_nonneg (A-v),mul_pos (sub_pos.mpr l) pos]
    have point i (pi : 0<p i) : |x i|=c := by
      apply (cell _).2.mp; apply mul_left_cancel₀ pi.ne'
      apply (sum_eq_sum_iff_of_le (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (cell (x i)).1
        (np i))).mp _ i (mem_univ i); rw [total,←sum_mul,one,one_mul,same]
    have weighted i : p i*w (x i)*x i=w c*(p i*x i) := by
      by_cases z : p i=0; · simp [z]
      have e := point i ((np i).lt_of_ne (Ne.symm z))
      rcases abs_eq_abs.mp (show |x i|=|c| by rwa [abs_of_pos pc]) with m|m <;> simp [m,w,
        cosh_neg] <;> ring
    refine ⟨point,?_⟩
    have h : B=w c*(∑ i,p i*x i) := by dsimp only [B]; simp_rw [weighted,←mul_sum]
    exact (mul_eq_zero.mp (h.symm.trans bz)).resolve_left (wp c).ne'
  · rintro ⟨supp,mean⟩; have cells i : p i*w (x i)=p i*w c ∧ p i*w (x i)*(x i)^2=(p i*w c)*c^2 := by
      by_cases z : p i=0; · simp [z]
      have h := supp i ((np i).lt_of_ne (Ne.symm z))
      rcases abs_eq_abs.mp (show |x i|=|c| by rwa [abs_of_pos pc]) with m|m <;> simp [m,w]
    have a : A=w c := by dsimp only [A]; simp_rw [(cells _).1,←sum_mul,one,one_mul]
    have b : B=0 := by
      dsimp only [B]; simp_rw [(cells _).1,mul_right_comm _ (w c),←sum_mul,mean,zero_mul]
    have e : C=w c*c^2 := by dsimp only [C]; simp_rw [(cells _).2,←sum_mul,one,one_mul]
    rw [a,b,e]; ring

end MathlibExt.Probability
