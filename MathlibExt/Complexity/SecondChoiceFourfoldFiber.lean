/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem splitPositiveSum (l t : ℝ) (pl : 0 < l) (pt : 0 < t) (disc : 4 * t < l ^ 2) :
    ∃ a b : ℝ,0<a ∧ a<b ∧ a+b=l ∧ a*b=t ∧
      ∀ x y : ℝ,x+y=l → x*y=t → (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  let d := sqrt (l^2-4*t); have pd : 0<d := sqrt_pos.mpr (sub_pos.mpr disc)
  have sq : d^2=l^2-4*t := sq_sqrt (sub_nonneg.mpr disc.le)
  have dl : d<l := (sq_lt_sq₀ pd.le pl.le).mp (by nlinarith only [sq,pt])
  let a := (l-d)/2; let b := (l+d)/2
  have sum : a+b=l := by dsimp only [a,b]; ring
  have mul : a*b=t := by dsimp only [a,b]; nlinarith only [sq]
  refine ⟨a,b,by dsimp only [a]; linarith only [dl],by dsimp only [a,b]; linarith only [pd],sum,
    mul,?_⟩
  intro x y s p
  have eq := mul_eq_zero.mp (show (x-a)*(x-b)=0 by linear_combination x*(s-sum)-p+mul)
  rcases eq with e|e
  · exact Or.inl ⟨sub_eq_zero.mp e,by linarith only [s,sum,e]⟩
  · exact Or.inr ⟨sub_eq_zero.mp e,by linarith only [s,sum,e]⟩

/-- **An unequal second-pick histogram can arise from exactly four ordered three-label laws.**
Sample from three positive label masses summing to one, delete the selected label and sample
again proportionally among those left. Observe only the second name. Prescribe its first-label
share $1/3<r\le17/50$ and equal shares for the other two labels. There are precisely four
ordered baseline laws. Two have equal masses for the last two labels but different first
masses; the others have a common first mass and strictly unequal last masses in either order.
None of these histograms is uniform.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product law for independent
sampling. The four-way second-choice ambiguity is proved here. -/
theorem second_choice_fourfold_fiber (r : ℝ) (hr : r ∈ Ioc (1 / 3 : ℝ) (17 / 50)) :
    let R := fun a b c : ℝ => a*(b/(1-b)+c/(1-c))
    let ok := fun x y z : ℝ => 0<x ∧ 0<y ∧ 0<z ∧ x+y+z=1
    ∃ u v h a b : ℝ,0<u ∧ u<v ∧ v<1 ∧ 0<h ∧ 0<a ∧ a<b ∧ h+a+b=1 ∧
      ∀ x y z : ℝ,(ok x y z ∧ R x y z=r ∧ R y x z=R z x y) ↔
        (x=u ∧ y=(1-u)/2 ∧ z=(1-u)/2) ∨ (x=v ∧ y=(1-v)/2 ∧ z=(1-v)/2) ∨
          (x=h ∧ y=a ∧ z=b) ∨ (x=h ∧ y=b ∧ z=a) := by
  intro R ok; have pr : 0<r := by linarith only [hr.1]
  have rr : r<1 := by linarith only [hr.2]
  let l := (2-r)/2; let t := r/2
  have L : 0<l := by dsimp only [l]; linarith only [rr]
  have T : 0<t := half_pos pr
  have disc : 4*t<l^2 := by
    have s : 0≤17/50-r := sub_nonneg.mpr hr.2
    dsimp only [l,t]; nlinarith only [mul_nonneg s (show 0≤12-r-17/50 by linarith only [rr])]
  obtain ⟨u,v,pu,uv,sum,prod,roots⟩ := splitPositiveSum l t L T disc
  have v1 : v<1 := by dsimp only [l] at sum; linarith only [sum,pu,pr]
  let h := (1-r)/(3-r); have den : 0<3-r := by linarith only [rr]
  have ph : 0<h := div_pos (sub_pos.mpr rr) den
  have h4 : h<1/4 := (div_lt_iff₀ den).mpr (by linarith only [hr.1])
  let k := h^2/(1-2*h); have d : 0<1-2*h := by linarith only [h4]
  have pk : 0<k := div_pos (sq_pos_of_pos ph) d
  have k8 : k<1/8 := by
    apply (div_lt_iff₀ d).mpr
    nlinarith only [mul_pos (show 0<1/4-h by linarith only [h4]) (show 0<h+1/2 by linarith only
      [ph])]
  have dd : 4*k<(1-h)^2 := by nlinarith only [k8,h4,sq_nonneg (h-1/4)]
  obtain ⟨a,b,pa,ab,su,abp,mates⟩ := splitPositiveSum (1-h) k (by linarith only [h4]) pk dd
  have dh : h*(3-r)=1-r := div_mul_cancel₀ _ den.ne'
  have dk : k*(1-2*h)=h^2 := div_mul_cancel₀ _ d.ne'
  have characterize x y z (good : ok x y z) :
      (R x y z=r ∧ R y x z=R z x y) ↔
        (y=z ∧ 2*x^2+(r-2)*x+r=0) ∨ (x=h ∧ y*z=k) := by
    obtain ⟨px,py,pz,unit⟩ := good
    have dx : 0<1-x := by linarith only [py,pz,unit]
    have dy : 0<1-y := by linarith only [px,pz,unit]
    have dz : 0<1-z := by linarith only [px,py,unit]
    let D := (1-y)*(1-z)
    have pD : 0<D := mul_pos dy dz
    have eqD : D=x+y*z := by dsimp only [D]; linear_combination -unit
    have read : R x y z=r ↔ x*(1-x-2*y*z)=r*D := by
      dsimp only [R,D]; constructor <;> intro e
      · field_simp [dy.ne',dz.ne'] at e; linear_combination e-x*unit
      · field_simp [dy.ne',dz.ne']; linear_combination e+x*unit
    have same : R y x z=R z x y ↔ (y-z)*(x^2-(1-2*x)*(y*z))=0 := by
      dsimp only [R]; constructor <;> intro e
      · field_simp [dx.ne',dy.ne',dz.ne'] at e; linear_combination e+x*(y-z)*unit
      · field_simp [dx.ne',dy.ne',dz.ne']; linear_combination e-x*(y-z)*unit
    have symmBranch (e : y=z) : R x y z=r ↔ 2*x^2+(r-2)*x+r=0 := by
      have a : y=(1-x)/2 := by linarith only [unit,e]
      have b : z=(1-x)/2 := by linarith only [unit,e]
      have q : R x y z=2*x*(1-x)/(1+x) := by
        dsimp only [R]; rw [a,b,show 1-(1-x)/2=(1+x)/2 by ring]
        field_simp [(by positivity : 1+x≠0)]; ring
      rw [q,div_eq_iff (by positivity)]; constructor <;> intro ex <;> linear_combination -ex
    rw [read,same]; constructor
    · rintro ⟨e,zp⟩; rcases mul_eq_zero.mp zp with sym|asym
      · left; have yz := sub_eq_zero.mp sym; exact ⟨yz,(symmBranch yz).mp (read.mpr e)⟩
      · right; rw [eqD] at e
        have pole : x*(3-r)=1-r := by
          apply mul_right_cancel₀ px.ne'
          linear_combination -(1-2*x)*e+(2*x+r)*asym
        have eq := mul_right_cancel₀ den.ne' (pole.trans dh.symm); subst x
        exact ⟨rfl,mul_right_cancel₀ d.ne'
          (show y*z*(1-2*h)=k*(1-2*h) by linear_combination -asym-dk)⟩
    · rintro (⟨sym,quad⟩|⟨rfl,cross⟩)
      · exact ⟨read.mp ((symmBranch sym).mpr quad),by rw [sym,sub_self,zero_mul]⟩
      · simp only [mul_assoc (2:ℝ),eqD,cross]; constructor
        · apply mul_right_cancel₀ d.ne'; linear_combination -h*dh-(r+2*h)*dk
        · linear_combination -(y-z)*dk
  refine ⟨u,v,h,a,b,pu,uv,v1,ph,pa,ab,by linarith only [su],?_⟩
  intro x y z; constructor
  · rintro ⟨good,e⟩; rcases (characterize _ _ _ good).mp e with ⟨sym,quad⟩|⟨eq,cross⟩
    · have f := mul_eq_zero.mp (show (x-u)*(x-v)=0 by dsimp only [l] at sum; dsimp only [t] at prod
                                                      linear_combination quad/2-x*sum+prod)
      dsimp only [ok] at good; rcases f with e|e
      · exact Or.inl ⟨sub_eq_zero.mp e,by linarith only [good.2.2.2,sym,e],by linarith only
          [good.2.2.2,sym,e]⟩
      · exact Or.inr (Or.inl ⟨sub_eq_zero.mp e,by linarith only [good.2.2.2,sym,e],
          by linarith only [good.2.2.2,sym,e]⟩)
    · subst x; rcases mates y z (by linarith only [good.2.2.2]) cross with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,e,f⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,e,f⟩))
  · have branch (x : ℝ) (px : 0<x) (x1 : x<1) (eq : x=u ∨ x=v) :
        ok x ((1-x)/2) ((1-x)/2) ∧ R x ((1-x)/2) ((1-x)/2)=r ∧ R ((1-x)/2) x ((1-x)/2)=R
          ((1-x)/2) x ((1-x)/2) := by
      have pp := half_pos (sub_pos.mpr x1)
      have good : ok x ((1-x)/2) ((1-x)/2) := ⟨px,pp,pp,by ring⟩
      refine ⟨good,(characterize _ _ _ good).mpr (Or.inl ⟨rfl,?_⟩)⟩
      dsimp only [l] at sum; dsimp only [t] at prod; rcases eq with rfl|rfl
      · linear_combination 2*x*sum-2*prod
      · linear_combination 2*x*sum-2*prod
    rintro (⟨e,i,j⟩|⟨e,i,j⟩|⟨e,i,j⟩|⟨e,i,j⟩) <;> rw [e,i,j]
    · exact branch _ pu (uv.trans v1) (Or.inl rfl)
    · exact branch _ (pu.trans uv) v1 (Or.inr rfl)
    · have good : ok h a b := ⟨ph,pa,pa.trans ab,by linarith only [su]⟩
      exact ⟨good,(characterize _ _ _ good).mpr (Or.inr ⟨rfl,abp⟩)⟩
    · have good : ok h b a := ⟨ph,pa.trans ab,pa,by linarith only [su]⟩
      exact ⟨good,(characterize _ _ _ good).mpr (Or.inr ⟨rfl,(mul_comm ..).trans abp⟩)⟩

end MathlibExt.Probability
