/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Sharp squared change of binary posteriors at a rare baseline prevalence.**
Multiplying all odds by $1+c>1$ replaces a risk $x$ by $(1+c)x/(1+cx)$. Let $D(x)$
be the square of this change. There is a unique $0<a<1/3$ with $ca^2+(3+c)a=1$.
For baseline mean $0\le m\le a$, the largest average of $D(x)$ over risk mixtures is
$mD(a)/a$. A distribution on zero and $a$ attains it, and equality requires every
positive-mass risk prediction to be one of those two values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, uses binary variables with individual biases. The
sharp mean-square sensitivity to a common odds shift for rare calibrated risks is proved here. -/
theorem rare_prior_squared_drift (c : ℝ) (pc : 0 < c) :
    let D := fun x : ℝ => ((1+c)*x/(1+c*x)-x)^2
    ∃ a∈Set.Ioo (0:ℝ) (1/3), c*a^2+(3+c)*a=1 ∧
      (∀ z∈Set.Icc (0:ℝ) 1,c*z^2+(3+c)*z=1 ↔ z=a) ∧
      ∀ m∈Set.Icc (0:ℝ) a, (0≤m/a ∧ m/a≤1 ∧ (1-m/a)*D 0+(m/a)*D a=m*D a/a) ∧
        ∀ {I : Type} [Fintype I] (p x : I → ℝ), (∀ i,0≤p i) → (∑ i,p i)=1 →
          (∀ i,x i∈Set.Icc (0:ℝ) 1) → (∑ i,p i*x i)=m →
          (∑ i,p i*D (x i))≤m*D a/a ∧
            ((∑ i,p i*D (x i))=m*D a/a ↔ ∀ i,0<p i → x i=0 ∨ x i=a) := by
  intro D
  let f := fun z : ℝ => c*z^2+(3+c)*z
  have up : 1<f (1/3) := by dsimp only [f]; linarith only [pc]
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/3)
    (f := f) (by dsimp only [f]; fun_prop) ⟨by norm_num [f],up.le⟩
  have pa : 0<a := ha.1.lt_of_ne (by intro h; rw [←h] at ea; norm_num [f] at ea)
  have aa : a<1/3 := ha.2.lt_of_ne (by intro h; rw [h] at ea; linarith only [ea,up])
  change c*a^2+(3+c)*a=1 at ea
  have den x (h : 0≤x) : 0<1+c*x := by linarith only [mul_nonneg pc.le h]
  have da := den a pa.le
  have unique z (hz : z∈Icc (0:ℝ) 1) (e : c*z^2+(3+c)*z=1) : z=a := by
    have h : (z-a)*(c*(z+a)+3+c)=0 := by linear_combination e-ea
    have pos : 0<c*(z+a)+3+c := by linarith only [mul_nonneg pc.le (add_nonneg hz.1 pa.le),pc]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right pos.ne')
  have ca : c=(1-3*a)/(a*(1+a)) := (eq_div_iff (mul_pos pa (by linarith : 0<1+a)).ne').mpr
    (by linarith only [ea])
  have simple : 1+c*a=2*(1-a)/(1+a) := by rw [ca]; field_simp [pa.ne',show 1+a≠0 by linarith]; ring
  have edge : 0<(1-a)^2/a-(1+c*a)^2 := by
    have h : (1-a)^2/a-(1+c*a)^2=(1-a)^4/(a*(1+a)^2) := by
      rw [simple]; field_simp [pa.ne',show 1+a≠0 by linarith]; ring
    rw [h]; exact div_pos (pow_pos (by linarith : 0<1-a) _) (mul_pos pa (by positivity))
  let g := fun x : ℝ => x*D a/a-D x
  have cert x (hx : x∈Icc (0:ℝ) 1) : 0≤g x ∧ (g x=0 ↔ x=0 ∨ x=a) := by
    have dx := den x hx.1
    let b := (1-a)^2/a-(1+c*a)^2*x
    have pb : 0<b := by
      dsimp only [b]; nlinarith only [edge,mul_nonneg (sq_nonneg (1+c*a)) (sub_nonneg.mpr hx.2)]
    have red t (ht : 0≤t) : D t=(c*t*(1-t)/(1+c*t))^2 := by
      dsimp only [D]; congr 1; field_simp [(den t ht).ne']; ring
    have num : a^2*(1-a)^2*(1+c*x)^2-a*x*(1-x)^2*(1+c*a)^2=
        (x-a)^2*((1-a)^2-a*(1+c*a)^2*x) := by
      rw [ca]; field_simp [pa.ne',show 1+a≠0 by linarith]; ring
    have alg (u v : ℝ) (hu : u≠0) (hv : v≠0)
        (e : a^2*(1-a)^2*v^2-a*x*(1-x)^2*u^2=(x-a)^2*((1-a)^2-a*u^2*x)) :
        x*(c*a*(1-a)/u)^2/a-(c*x*(1-x)/v)^2=
          c^2*x*(x-a)^2*((1-a)^2/a-u^2*x)/(u^2*v^2) := by
      field_simp [hu,hv,pa.ne']; linear_combination x*e
    have h : g x=c^2*x*(x-a)^2*b/((1+c*a)^2*(1+c*x)^2) := by
      dsimp only [g,b]; rw [red a pa.le,red x hx.1]; exact alg _ _ da.ne' dx.ne' num
    rw [h]
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hx.1) (sq_nonneg _)) pb.le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)),?_⟩
    simp [div_eq_zero_iff,mul_eq_zero,pc.ne',pb.ne',da.ne',dx.ne',sub_eq_zero]
  refine ⟨a,⟨pa,aa⟩,ea,fun z hz => ⟨unique z hz,fun h => h ▸ ea⟩,?_⟩
  intro m hm; refine ⟨⟨div_nonneg hm.1 pa.le,(div_le_one pa).mpr hm.2,?_⟩,?_⟩
  · have z : D 0=0 := by simp [D]
    rw [z,mul_zero,zero_add]; ring
  · intro I inst p x hp _ hx mean
    have nn i := mul_nonneg (hp i) (cert _ (hx i)).1
    have e : m*D a/a-(∑ i,p i*D (x i))=∑ i,p i*g (x i) := by
      dsimp only [g]; simp_rw [mul_sub,sum_sub_distrib]; rw [←mean,sum_mul,sum_div]
      congr 1; apply sum_congr rfl; intro i _; ring
    refine ⟨sub_nonneg.mp (e ▸ sum_nonneg (fun i _ => nn i)),?_⟩
    rw [eq_comm,←sub_eq_zero,e,sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
    simp only [Finset.mem_univ,true_implies,mul_eq_zero,(cert _ (hx _)).2]
    apply forall_congr'; intro i; constructor
    · rintro (zero|hit) h; · exact False.elim (h.ne' zero)
      exact hit
    · intro h; rcases (hp i).eq_or_lt with z|l
      · exact Or.inl z.symm
      · exact Or.inr (h l)

end MathlibExt.Probability
