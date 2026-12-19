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

/-- **The odds-reversal window for two equal-odds strata has a geometric center.**
Two positive binary tables have the same odds ratio $k>1$. Add $z>0$ copies of the
second to the first, and let $R(z)$ denote their pooled odds ratio. Write $E$ for the
mixed numerator minus $k$ times the mixed denominator coefficient, and $H$ for the
minimum scaled denominator below. In the reversal regime $E<-(k-1)H$, the mixtures
with $R(z)<1$ form an explicit open interval. Its geometric center both minimizes
$R$ uniquely and gives minimum value $k+E/H$. The two endpoints have pooled odds one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. The full reversal window and its geometric center for two strata with common
odds ratio above one is proved here. -/
theorem pooled_odds_excursion (a b c d A B C D k : ℝ) (pb : 0 < b) (pc : 0 < c)
    (pB : 0 < B) (pC : 0 < C) (pk : 1 < k) (e : a * d = k * b * c) (f : A * D = k * B * C) :
    let R := fun z => (a+z*A)*(d+z*D)/((b+z*B)*(c+z*C))
    let E := a*D+A*d-k*(b*C+B*c); let t := sqrt (b*c)/sqrt (B*C)
    let H := b*C+B*c+2*sqrt (b*c)*sqrt (B*C)
    E< -(k-1)*H → let G := (k-1)*(B*C)
    let m := -((k-1)*(b*C+B*c)+E)/(2*G); let v := sqrt (m^2-t^2)
    let l := m-v; let h := m+v
    0<l ∧ l<t ∧ t<h ∧ l*h=t^2 ∧ R l=1 ∧ R h=1 ∧ R t=k+E/H ∧
      ∀ z>0,(R z<1 ↔ l<z ∧ z<h) ∧ R t≤R z ∧ (R z=R t ↔ z=t) := by
  intro R E t H rev G m v l h
  let u := sqrt (b*c); let w := sqrt (B*C)
  have pu : 0<u := sqrt_pos.mpr (mul_pos pb pc); have pw : 0<w := sqrt_pos.mpr (mul_pos pB pC)
  have u2 : u^2=b*c := sq_sqrt (mul_pos pb pc).le; have w2 : w^2=B*C := sq_sqrt (mul_pos pB pC).le
  have pt : 0<t := div_pos pu pw; have pg : 0<G := mul_pos (sub_pos.mpr pk) (mul_pos pB pC)
  have ph : 0<H := by change 0<b*C+B*c+2*u*w; positivity
  have delta : E<0 := rev.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr pk)) ph)
  have tw : t*w=u := by change u/w*w=u; field_simp
  have tG : t*G=(k-1)*(u*w) := by dsimp only [G]; rw [←w2,←tw]; ring
  have t2G : t^2*G=(k-1)*(b*c) := by rw [←u2,←tw]; dsimp only [G]; rw [←w2]; ring
  have mid : m*(2*G)= -((k-1)*(b*C+B*c)+E) := (div_mul_cancel₀ _ (mul_pos two_pos pg).ne')
  have tm : t<m := by
    apply (lt_div_iff₀ (mul_pos two_pos pg)).mpr
    change E< -(k-1)*(b*C+B*c+2*u*w) at rev; linarith only [rev,tG]
  have rpos : 0<m^2-t^2 := by nlinarith only [mul_pos (sub_pos.mpr tm) (add_pos (pt.trans tm) pt)]
  have pv : 0<v := sqrt_pos.mpr rpos; have v2 : v^2=m^2-t^2 := sq_sqrt rpos.le
  have prod : l*h=t^2 := by dsimp only [l,h]; linarith only [v2]
  have th : t<h := by dsimp only [h]; linarith only [tm,pv]
  have pl : 0<l := by
    by_contra! h0
    nlinarith only [prod,sq_pos_of_pos pt,mul_nonpos_of_nonpos_of_nonneg h0 (pt.trans th).le]
  have lt : l<t := by
    by_contra! h0; nlinarith only [prod,mul_le_mul_of_nonneg_right h0 (pt.trans th).le,
      mul_lt_mul_of_pos_left th pt]
  let den := fun z => (b+z*B)*(c+z*C)
  have pden z (pz : 0<z) : 0<den z :=
    mul_pos (add_pos pb (mul_pos pz pB)) (add_pos pc (mul_pos pz pC))
  have factor z : (a+z*A)*(d+z*D)-den z=G*(z-l)*(z-h) := by
    have ends : l+h=2*m := by dsimp only [l,h]; ring
    dsimp only [den,G,E] at mid t2G ⊢; linear_combination e+z^2*f+z*mid+G*z*ends-G*prod-t2G
  have endpoint z (pz : 0<z) (zero : G*(z-l)*(z-h)=0) : R z=1 :=
    (div_eq_one_iff_eq (pden z pz).ne').mpr (sub_eq_zero.mp ((factor z).trans zero))
  have scale z : den z=z*H+(u-z*w)^2 := by
    change (b+z*B)*(c+z*C)=z*(b*C+B*c+2*u*w)+(u-z*w)^2; linear_combination -u2-z^2*w2
  have err z (pz : 0<z) : R z=k+z*E/den z := by
    apply (div_eq_iff (pden z pz).ne').mpr
    rw [add_mul k (z*E/den z) (den z),div_mul_cancel₀ _ (pden z pz).ne']
    dsimp only [den,E]; linear_combination e+z^2*f
  have opt : R t=k+E/H := by rw [err t pt,scale,tw,sub_self]; simp; field_simp
  refine ⟨pl,lt,th,prod,endpoint l pl (by ring),endpoint h (pt.trans th) (by ring),opt,?_⟩
  intro z pz; have pd := pden z pz
  have neg x : G*x<0 ↔ x<0 := by
    constructor
    · intro v; by_contra! non; exact v.not_ge (mul_nonneg pg.le non)
    · exact mul_neg_of_pos_of_neg pg
  have region : R z<1 ↔ l<z ∧ z<h := by
    rw [show R z=(a+z*A)*(d+z*D)/den z by rfl,div_lt_one pd,←sub_neg,factor,
      mul_assoc,neg,mul_neg_iff]
    constructor
    · rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith only [p,q,lt,th]
    · rintro ⟨p,q⟩; exact Or.inl ⟨sub_pos.mpr p,sub_neg.mpr q⟩
  refine ⟨region,?_,?_⟩
  · have v : E/H≤z*E/den z := by
      apply (div_le_div_iff₀ ph pd).mpr; rw [scale]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg delta.le (sq_nonneg (u-z*w))]
    linarith only [opt,err z pz,v]
  · rw [opt,err z pz,add_right_inj,div_eq_div_iff pd.ne' ph.ne',scale]; constructor
    · intro eq; have zero : E*(u-z*w)^2=0 := by linear_combination -eq
      have q := sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left delta.ne)
      apply mul_right_cancel₀ pw.ne'; rw [tw]; linarith only [q]
    · rintro rfl; rw [tw]; ring

end MathlibExt.Probability
