/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem parityScaleFit (u v t : ℝ) (pu : 0 < u) (pv : 0 < v) (pt : 0 < t) :
    (∃ a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ a+b+c=t ∧ a*b+a*c+b*c=u ∧ a*b*c/(a+b+c)=v) ↔
      4*v*t^4+4*u^3≤(u^2+18*u*v-27*v^2)*t^2 := by
  let D := (u^2+18*u*v-27*v^2)*t^2-4*v*t^4-4*u^3
  let P := fun x : ℝ => x^3-t*x^2+u*x-t*v
  have realpos x (h : P x=0) : 0<x := by
    by_contra! no; dsimp only [P] at h
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg no (sq_nonneg x),mul_nonneg pt.le (sq_nonneg x),
      mul_nonpos_of_nonneg_of_nonpos pu.le no,mul_pos pt pv,h]
  constructor
  · rintro ⟨a,b,c,_,_,_,s,w,z⟩
    have p : t*v=a*b*c := by rw [s] at z; have := (div_eq_iff pt.ne').mp z; linarith only [this]
    have f : D=((a-b)*(a-c)*(b-c))^2 := by
      dsimp only [D]; calc
        _ = u^2*t^2+18*u*t*(t*v)-27*(t*v)^2-4*t^3*(t*v)-4*u^3 := by ring
        _ = _ := by rw [p,←s,←w]; ring
    have h : 0≤D := f ▸ sq_nonneg _; dsimp only [D] at h; linarith only [h]
  · intro d; have posD : 0≤D := by dsimp only [D]; linarith only [d]
    let R := t+t*v+1; have pr : 1<R := by dsimp only [R]; nlinarith only [pt,mul_pos pt pv]
    have at0 : P 0≤0 := by dsimp only [P]; nlinarith only [mul_pos pt pv]
    have atR : 0≤P R := by
      have rr : t*v+1≤R^2*(R-t) := by
        have b : 1≤R^2 := by nlinarith only [pr,sq_nonneg (R-1)]
        have h : R-t=t*v+1 := by dsimp [R]; ring
        nlinarith only [mul_nonneg (sub_nonneg.mpr b) (show 0≤t*v+1 by positivity),h,
          show R^2*(R-t)=R^2*(t*v+1) by rw [h]]
      dsimp only [P]; nlinarith only [rr,mul_pos pu (zero_lt_one.trans pr)]
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (zero_lt_one.trans pr).le
      (show Continuous P by dsimp [P]; fun_prop).continuousOn ⟨at0,atR⟩
    have positive := realpos r hr; let s := t-r; let k := t*v/r
    have sk : r+s=t := by dsimp [s]; ring
    have prod : r*k=t*v := by dsimp only [k]; rw [mul_comm,div_mul_cancel₀ _ positive.ne']
    have pair : k+r*s=u := by
      apply mul_left_cancel₀ positive.ne'; dsimp only [P] at hr
      dsimp only [s]; linear_combination prod-hr
    have discr : D=(r^2-r*s+k)^2*(s^2-4*k) := by
      dsimp only [D]; calc
        _ = u^2*t^2+18*u*t*(t*v)-27*(t*v)^2-4*t^3*(t*v)-4*u^3 := by ring
        _ = _ := by rw [←prod,←sk,←pair]; ring
    have dp : 0≤s^2-4*k := by
      by_cases zero : r^2-r*s+k=0
      · nlinarith only [sq_nonneg (2*r-s),zero]
      · rw [discr] at posD; exact nonneg_of_mul_nonneg_right posD (sq_pos_of_ne_zero zero)
    let b := (s+sqrt (s^2-4*k))/2; let c := (s-sqrt (s^2-4*k))/2
    have sum : b+c=s := by dsimp only [b,c]; ring
    have bc : b*c=k := by dsimp only [b,c]; linear_combination -sq_sqrt dp/4
    have poly x : P x=(x-r)*(x-b)*(x-c) := by
      dsimp only [P]; rw [←prod,←sk,←pair,←sum,←bc]; ring
    refine ⟨r,b,c,positive,realpos b (by rw [poly]; ring),realpos c (by rw [poly]; ring),?_,?_,?_⟩
    · linarith only [sum,sk]
    · linear_combination pair+bc+r*sum
    · apply (div_eq_iff (by linarith only [sum,sk,pt] : r+b+c≠0)).mpr
      linear_combination prod+r*bc-v*(sk+sum)

/-- **Separate even and odd count histograms give an exact interval of hidden scales.**
For three independent positive-odds bits, let $u$ be the two-to-zero count ratio and $v$
the three-to-one ratio. The linear coefficient $t$ of the count polynomial relative to
its constant term is not observed. When $u>9v$, its squared value ranges over the whole
nondegenerate interval below, including both endpoints. Thus even exact parity-specific
histograms do not determine the unnormalized three-bit law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers coordinate-specific biases in a product
of bits. Recovery of the entire relative-scale interval for separately normalized even and odd
counts is proved here. -/
theorem three_coin_parity_scale (u v : ℝ) (pv : 0 < v) (spread : 9 * v < u) :
    let G := u^2+18*u*v-27*v^2; let k := sqrt ((u-v)*(u-9*v)^3)
    let L := (G-k)/(8*v); let H := (G+k)/(8*v)
    0<L ∧ L<H ∧ {s : ℝ | ∃ a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ a*b+a*c+b*c=u ∧
      a*b*c/(a+b+c)=v ∧ (a+b+c)^2=s}=Set.Icc L H := by
  intro G k L H
  have pu : 0<u := by linarith only [pv,spread]
  have pos : 0<(u-v)*(u-9*v)^3 :=
    mul_pos (by linarith only [pv,spread]) (pow_pos (sub_pos.mpr spread) _)
  have pk : 0<k := sqrt_pos.mpr pos; have k2 := sq_sqrt pos.le; change k^2=_ at k2
  have pG : 0<G := by
    dsimp only [G]; nlinarith only [sq_pos_of_pos pu,mul_pos pv (sub_pos.mpr spread)]
  have diff : G^2-k^2=64*v*u^3 := by dsimp only [G]; linear_combination -k2
  have below : k<G := by nlinarith only [diff,mul_pos pv (pow_pos pu 3),pk,pG]
  have den : 0<8*v := by positivity
  have lo : 0<L := div_pos (sub_pos.mpr below) den
  have lh : L<H := (div_lt_div_iff_of_pos_right den).mpr (by linarith only [pk])
  have quad t : 4*v*t^4+4*u^3≤G*t^2 ↔ t^2∈Set.Icc L H := by
    have product : 16*v*(4*v*t^4+4*u^3-G*t^2)=(8*v*t^2-G+k)*(8*v*t^2-G-k) := by
      linear_combination -diff
    rw [Set.mem_Icc,div_le_iff₀ den,le_div_iff₀ den]
    constructor
    · intro b; have z : (8*v*t^2-G+k)*(8*v*t^2-G-k)≤0 := by
        rw [←product]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr b)
      rcases mul_nonpos_iff.mp z with h|h <;> constructor <;> linarith only [h.1,h.2,pk]
    · rintro ⟨a,b⟩; have z := mul_nonpos_of_nonneg_of_nonpos
        (show 0≤8*v*t^2-G+k by linarith only [a]) (show 8*v*t^2-G-k≤0 by linarith only [b])
      rw [←product] at z; exact sub_nonpos.mp (nonpos_of_mul_nonpos_right z (by positivity))
  refine ⟨lo,lh,Set.ext fun s => ?_⟩
  constructor
  · rintro ⟨a,b,c,pa,pb,pc,p,q,rfl⟩
    apply (quad _).mp; exact (parityScaleFit u v (a+b+c) pu pv (by positivity)).mp
      ⟨a,b,c,pa,pb,pc,rfl,p,q⟩
  · intro h; have ps := lo.trans_le h.1; have e := sq_sqrt ps.le
    obtain ⟨a,b,c,pa,pb,pc,z,p,q⟩ := (parityScaleFit u v (sqrt s) pu pv (sqrt_pos.mpr ps)).mpr
      ((quad _).mpr (by rwa [e]))
    exact ⟨a,b,c,pa,pb,pc,p,q,z ▸ e⟩

end MathlibExt.Probability
