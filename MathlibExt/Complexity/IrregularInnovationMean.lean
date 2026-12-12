/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Optimal linear mean and the information gained by splitting a correlated step.**
Take an initial reading of variance one and successive innovations $X_{i+1}-r_iX_i$,
with $-1<r_i<1$. The readings have common mean, and these innovations are mutually
uncorrelated, orthogonal to the initial error, and have variances $1-r_i^2$. For an
unbiased linear combination the minimum variance is $1/D$, where
$D=1+\sum_i(1-r_i)/(1+r_i)$. The unique coefficients are $1/D$ initially and
$1/((1+r_i)D)$ on the innovations. For a step split into two with correlations
$a,b\in(0,1)$ and fixed product, equal correlations are uniquely best: the increase
in $D$ is strictly positive and maximal at $a=b=\sqrt{ab}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Remark 9.11, p. 255, describes successive steps of a stationary noise
chain. The minimum-variance linear mean fit for varying correlations and its exact excess
formula are proved here. -/
theorem irregular_innovation_mean {I : Type*} [Fintype I] (r : I → ℝ)
    (hr : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) :
    let d := fun x : ℝ => (1-x)/(1+x)
    let D := 1+∑ i,d (r i)
    let y := fun i => 1/((1+r i)*D)
    let V := fun (a : ℝ) (b : I → ℝ) => a^2+∑ i,(1-(r i)^2)*(b i)^2
    0<D ∧ (1/D+∑ i,(1-r i)*y i)=1 ∧ (∀ (a : ℝ) (b : I → ℝ),
      a+(∑ i,(1-r i)*b i)=1 →
      V a b-1/D=(a-1/D)^2+∑ i,(1-(r i)^2)*(b i-y i)^2 ∧
      (V a b=1/D ↔ a=1/D ∧ b=y)) ∧
      ∀ u v : ℝ,u∈Set.Ioo 0 1 → v∈Set.Ioo 0 1 →
        0<d u+d v-d (u*v) ∧ d u+d v≤2*d (sqrt (u*v)) ∧
        (d u+d v=2*d (sqrt (u*v)) ↔ u=v) := by
  intro d D y V
  have plus i : 0<1+r i := by linarith only [(hr i).1]
  have sub i : 0<1-r i := sub_pos.mpr (hr i).2
  have variance i : 0<1-(r i)^2 := by nlinarith only [mul_pos (plus i) (sub i)]
  have pd : 0<D := by
    have z := sum_nonneg (s := univ) (fun i _ => (div_pos (sub i) (plus i)).le)
    dsimp only [D,d]; linarith only [z]
  have linear i : (1-r i)*y i=d (r i)/D := by
    dsimp only [y,d]; field_simp [(plus i).ne',pd.ne']
  have total : 1/D+(∑ i,(1-r i)*y i)=1 := by
    simp_rw [linear]; rw [←sum_div,←add_div]; exact div_self pd.ne'
  have wy i : (1-(r i)^2)*y i=(1-r i)/D := by
    dsimp only [y]; field_simp [(plus i).ne',pd.ne']; ring
  refine ⟨pd,total,?_,?_⟩
  · intro a b eq
    have cell i : (1-(r i)^2)*(b i)^2-(1-(r i)^2)*(b i-y i)^2=
        (2*((1-r i)*b i)-(1-r i)*y i)/D := by
      linear_combination (2*b i-y i)*(wy i)
    have e := sum_congr (s₁ := univ) rfl (fun i _ => cell i)
    rw [sum_sub_distrib,←sum_div,sum_sub_distrib,←mul_sum] at e
    have key : V a b-1/D=(a-1/D)^2+∑ i,(1-(r i)^2)*(b i-y i)^2 := by
      have sb : (∑ i,(1-r i)*b i)=1-a := by linarith only [eq]
      have sy : (∑ i,(1-r i)*y i)=1-1/D := by linarith only [total]
      rw [sb,sy] at e; dsimp only [V]; field_simp [pd.ne'] at e ⊢
      linear_combination e
    refine ⟨key,⟨?_,?_⟩⟩
    · intro tie; rw [tie,sub_self] at key
      have nn i := mul_nonneg (variance i).le (sq_nonneg (b i-y i))
      have s := sum_nonneg (s := univ) (fun i _ => nn i)
      have one : a=1/D := by nlinarith only [s,key,sq_nonneg (a-1/D)]
      refine ⟨one,funext (fun i => ?_)⟩
      rw [one,sub_self,zero_pow (by decide : 2≠0),zero_add] at key
      have val := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp key.symm i (mem_univ _)
      have zero := (mul_eq_zero.mp val).resolve_left (variance i).ne'
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zero)
    · rintro ⟨rfl,rfl⟩; apply sub_eq_zero.mp; simpa using key
  · intro u v hu hv; let z := sqrt (u*v); have zp : 0<z := sqrt_pos.mpr (mul_pos hu.1 hv.1)
    have zz : z^2=u*v := sq_sqrt (mul_pos hu.1 hv.1).le
    have up := hu.1; have vp := hv.1
    have uv : u*v<1 := (mul_lt_mul_of_pos_right hu.2 vp).trans_le (by simpa using hv.2.le)
    have U : 0<1+u := by positivity
    have Vp : 0<1+v := by positivity
    have UV : 0<1+u*v := by positivity
    have Zp : 0<1+z := by positivity
    have posR : 0<d u+d v-d (u*v) := by
      have id : d u+d v-d (u*v)=(1-u*v)*(1-u)*(1-v)/((1+u)*(1+v)*(1+u*v)) := by
        dsimp only [d]; field_simp [U.ne',Vp.ne',UV.ne']; ring
      rw [id]; exact div_pos (mul_pos (mul_pos (sub_pos.mpr uv) (sub_pos.mpr hu.2))
        (sub_pos.mpr hv.2)) (by positivity)
    have gap : 2*d z-(d u+d v)=(2*(1-z)*(u+v-2*z))/((1+z)*(1+u)*(1+v)) := by
      dsimp only [d]; field_simp [U.ne',Vp.ne',Zp.ne']; linear_combination -4*zz
    have am : 2*z≤u+v := by
      apply (sq_le_sq₀ (mul_pos two_pos zp).le (add_pos up vp).le).mp
      nlinarith only [zz,sq_nonneg (u-v)]
    have factor : 0<2*(1-z) := by nlinarith only [zz,uv,zp]
    have den : 0<(1+z)*(1+u)*(1+v) := by positivity
    have ge : d u+d v≤2*d z := by
      apply sub_nonneg.mp; rw [gap]
      exact div_nonneg (mul_nonneg factor.le (sub_nonneg.mpr am)) den.le
    refine ⟨posR,ge,?_⟩
    constructor
    · intro same; change d u+d v=2*d z at same; rw [same,sub_self] at gap
      have nul := (div_eq_zero_iff.mp gap.symm).resolve_right den.ne'
      have h := sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_left factor.ne')
      nlinarith only [congrArg (fun t : ℝ => t^2) h,zz,sq_nonneg (u-v)]
    · rintro rfl; simp [sqrt_mul_self hu.1.le,two_mul]

end MathlibExt.Probability
