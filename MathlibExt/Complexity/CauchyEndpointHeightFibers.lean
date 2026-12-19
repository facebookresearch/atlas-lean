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
open Real

/-- **Two endpoint heights of a Cauchy density have zero, one or two location-scale fits.**
Let $a,b>0$ be the densities at zero and one multiplied by $\pi$. A fit exists exactly
when $ab\le1$. Below this bound the smaller fitted scale lies inside the semicircle
with diameter $[0,1]$ in the location-scale plane, and the larger one outside it.
At $ab=1$ they coincide on the circle. The reciprocal scales are the sum of the
reciprocal heights plus or minus an explicit square root.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, distinguishes a probability density from its
cumulative law. The two-point fitting ambiguity for a Cauchy density is proved here. -/
theorem cauchy_endpoint_height_fibers (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    let z := 1/a; let w := 1/b; let g := 2*sqrt (z*w-1)
    let h := z+w; let s := 1/(h+g); let t := 1/(h-g); let m := fun r => (1+(z-w)*r)/2
    let C := fun u r x : ℝ => r/((x-u)^2+r^2)
    let fits := fun u r => 0<r ∧ C u r 0=a ∧ C u r 1=b
    ((∃ u r,fits u r) ↔ a*b≤1) ∧ (a*b≤1 →
      (∀ u r,fits u r ↔ (u=m s ∧ r=s) ∨ (u=m t ∧ r=t)) ∧
      (a*b=1 ↔ s=t) ∧ (a*b<1 → (m s)*(m s-1)+s^2<0 ∧ 0<(m t)*(m t-1)+t^2)) := by
  intro z w g h s t m C fits; have pz : 0<z := one_div_pos.mpr pa
  have pw : 0<w := one_div_pos.mpr pb
  have zz : z*a=1 := div_mul_cancel₀ _ pa.ne'; have ww : w*b=1 := div_mul_cancel₀ _ pb.ne'
  have zw : z*w*(a*b)=1 := by linear_combination w*b*zz+ww
  have ph : 0<h := add_pos pz pw
  have cap : a*b≤1 ↔ 0≤z*w-1 := by
    have q := mul_pos pa pb; constructor
    · intro v; apply (mul_le_mul_iff_left₀ q).mp; linarith only [v,zw]
    · intro v; nlinarith only [mul_nonneg v q.le,zw]
  have forward u r (fit : fits u r) : u=m r ∧ (1/r-h)^2=4*(z*w-1) := by
    obtain ⟨pr,l,v⟩ := fit
    have L := (div_eq_iff (by positivity : (0-u)^2+r^2≠0)).mp l
    have R := (div_eq_iff (by positivity : (1-u)^2+r^2≠0)).mp v
    have left : u^2+r^2=z*r := by linear_combination -z*L-(u^2+r^2)*zz
    have right : (1-u)^2+r^2=w*r := by linear_combination -w*R-((1-u)^2+r^2)*ww
    have center : u=m r := by dsimp only [m]; linear_combination (left-right)/2
    refine ⟨center,?_⟩; rw [center] at left; dsimp only [m] at left
    dsimp only [h]; field_simp [pr.ne']; linear_combination 4*left
  have valid (ok : a*b≤1) : 0<s ∧ 0<t ∧ g^2=4*(z*w-1) := by
    have e := sq_sqrt (cap.mp ok); have pg : 0≤g := mul_nonneg (by norm_num) (sqrt_nonneg _)
    have g2 : g^2=4*(z*w-1) := by dsimp only [g]; linear_combination 4*e
    have diff : 0<h-g := by dsimp only [h] at *; nlinarith only [g2,sq_nonneg (z-w),ph,pg]
    exact ⟨one_div_pos.mpr (add_pos_of_pos_of_nonneg ph pg),one_div_pos.mpr diff,g2⟩
  have back r (pr : 0<r) (eq : (1/r-h)^2=4*(z*w-1)) : fits (m r) r := by
    dsimp only [h] at eq; field_simp [pr.ne'] at eq
    have L : (m r)^2+r^2=z*r := by dsimp only [m]; linear_combination eq/4
    have R : (1-m r)^2+r^2=w*r := by dsimp only [m]; linear_combination eq/4
    refine ⟨pr,(div_eq_iff (by positivity)).mpr ?_,(div_eq_iff (by positivity)).mpr ?_⟩
    · rw [zero_sub,neg_sq,L]; linear_combination -r*zz
    · rw [R]; linear_combination -r*ww
  have classify (ok : a*b≤1) : (∀ u r,fits u r ↔ (u=m s ∧ r=s) ∨ (u=m t ∧ r=t)) := by
    obtain ⟨ps,pt,g2⟩ := valid ok
    have es : 1/s=h+g := by simp [s]
    have et : 1/t=h-g := by simp [t]
    intro u r; constructor
    · intro f; obtain ⟨i,j⟩ := forward _ _ f; rw [←g2] at j
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with v|v
      · have rr : r=s := inv_injective (by
          simpa only [one_div] using (show 1/r=1/s by linarith only [v,es]))
        exact Or.inl ⟨rr ▸ i,rr⟩
      · have rr : r=t := inv_injective (by
          simpa only [one_div] using (show 1/r=1/t by linarith only [v,et]))
        exact Or.inr ⟨rr ▸ i,rr⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · apply back _ ps; rw [es]; linear_combination g2
      · apply back _ pt; rw [et]; linear_combination g2
  refine ⟨⟨fun ⟨u,r,f⟩ => cap.mpr (by nlinarith only [(forward _ _ f).2,sq_nonneg (1/r-h)]),
    fun ok => ⟨m s,s,(classify ok _ _).mpr (Or.inl ⟨rfl,rfl⟩)⟩⟩,fun ok => ?_⟩
  obtain ⟨ps,pt,g2⟩ := valid ok
  have es : (h+g)*s=1 := by dsimp only [s]; field_simp [(one_div_pos.mp ps).ne']
  have et : (h-g)*t=1 := by dsimp only [t]; field_simp [(one_div_pos.mp pt).ne']
  refine ⟨classify ok,⟨?_,?_⟩,?_⟩
  · intro eq; rw [eq,mul_one] at zw; have zero : g=0 := by nlinarith only [zw,g2]
    dsimp only [s,t]; rw [zero,add_zero,sub_zero]
  · intro eq; rw [eq] at es; have zero : g*t=0 := by linear_combination (es-et)/2
    have gg := (mul_eq_zero.mp zero).resolve_right pt.ne'; rw [gg] at g2
    have o : z*w=1 := by linarith only [g2]
    rwa [o,one_mul] at zw
  · intro less; have pg : 0<g := by
      apply mul_pos (by norm_num) (sqrt_pos.mpr _); by_contra! bad
      nlinarith only [mul_nonneg (sub_nonneg.mpr bad) (mul_pos pa pb).le,less,zw]
    have circle r (f : fits (m r) r) : (m r)*(m r-1)+r^2=(h*r-1)/2 := by
      have L := (div_eq_iff (by have := f.1; positivity : (0-m r)^2+r^2≠0)).mp f.2.1
      dsimp only [m,h] at *; linear_combination -z*L-(((1+(z-w)*r)/2)^2+r^2)*zz
    rw [circle s ((classify ok _ _).mpr (Or.inl ⟨rfl,rfl⟩)),
      circle t ((classify ok _ _).mpr (Or.inr ⟨rfl,rfl⟩))]
    constructor <;> nlinarith only [es,et,mul_pos pg ps,mul_pos pg pt]

end MathlibExt.Probability
