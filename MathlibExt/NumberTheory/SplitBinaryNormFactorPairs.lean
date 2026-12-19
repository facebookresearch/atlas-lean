/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Finset
private abbrev sol (t n : ℕ) := {v : ℤ × ℤ // v.1^2-(t:ℤ)^2*v.2^2=n}
private abbrev signed (t n : ℕ) := {v : ℤ × ℤ // v.1*v.2=n ∧ (2*(t:ℤ))∣v.2-v.1}
private def factors (t n : ℕ) := n.divisorsAntidiagonal.filter (fun v ↦ v.1 ≡ v.2 [MOD 2*t])
private def coordinates (t : ℕ) (v : ℤ × ℤ) := (v.1-t*v.2,v.1+t*v.2)
private lemma inverse (t : ℕ) (u v : ℤ) : (2*(t:ℤ))∣v-u ↔ ∃ p,coordinates t p=(u,v) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨(u+t*k,k),Prod.ext (by dsimp [coordinates]; ring) (by dsimp [coordinates]; linarith)⟩
  · rintro ⟨⟨x,y⟩,e⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact ⟨y,by dsimp; ring⟩
private def ident (t n : ℕ) (ht : 0 < t) : sol t n ≃ signed t n := by
  let f (p : sol t n) : signed t n := ⟨coordinates t p.val,by
    dsimp [coordinates]; linear_combination p.property,
    (inverse ..).mpr ⟨p.val,rfl⟩⟩
  apply Equiv.ofBijective f; constructor
  · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨a,b⟩,k⟩ e; have E := congrArg Subtype.val e
    obtain ⟨l,r⟩ := Prod.mk.inj E; change x-t*y=a-t*b at l; change x+t*y=a+t*b at r
    have yy : (t:ℤ)*y=t*b := by linarith
    exact Subtype.ext (Prod.ext (by linarith) (mul_left_cancel₀ (by exact_mod_cast ht.ne') yy))
  · rintro ⟨⟨u,v⟩,h,g⟩; obtain ⟨⟨x,y⟩,e⟩ := (inverse ..).mp g
    refine ⟨⟨(x,y),?_⟩,Subtype.ext e⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    dsimp [coordinates] at h ⊢; linear_combination h
private lemma count (t n : ℕ) (ht : 0 < t) (hn : 0 < n) :
    Nat.card (sol t n)=2*(factors t n).card := by
  classical
  let im (i : Bool) (a : ℕ) : ℤ := if i then a else -(a:ℤ)
  let f (z : Bool × factors t n) : signed t n := by
    obtain ⟨p,q⟩ := Finset.mem_filter.mp z.2.property
    have e := (Nat.mem_divisorsAntidiagonal.mp p).1; have d := Nat.modEq_iff_dvd.mp q
    exact ⟨(im z.1 z.2.val.1, im z.1 z.2.val.2),by
      cases z.1 <;> simp only [im,ite_false,Bool.false_eq_true,ite_true,neg_mul_neg,
        ← Int.natCast_mul,e],by
      cases z.1 <;> dsimp [im] <;> first
        | exact_mod_cast d
        | convert dvd_neg.mpr d using 1 <;> push_cast <;> ring⟩
  have absval (b : Bool) (x : ℕ) : (im b x).natAbs=x := by cases b <;> simp [im]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨u,⟨⟨a,b⟩,ha⟩⟩ ⟨v,⟨⟨c,d⟩,hc⟩⟩ e; have E := congrArg Subtype.val e
      have A := congrArg Int.natAbs (congrArg Prod.fst E)
      have B := congrArg Int.natAbs (congrArg Prod.snd E)
      change (im u a).natAbs=(im v c).natAbs at A; change (im u b).natAbs=(im v d).natAbs at B
      simp only [absval] at A B; subst c; subst d; congr 1
      have pos := Nat.left_ne_zero_of_mem_divisorsAntidiagonal (Finset.mem_filter.mp ha).1
      have H := congrArg Prod.fst E; change im u a=im v a at H
      cases u <;> cases v <;> simp [im] at * <;> omega
    · rintro ⟨⟨a,b⟩,ab,eq⟩; let u := a.natAbs; let v := b.natAbs
      have prod : u*v=n := by simpa [u,v,Int.natAbs_mul] using congrArg Int.natAbs ab
      have pos : (0:ℤ)<a*b := by rw [show a*b=(n:ℤ) from ab]; exact_mod_cast hn
      rcases mul_pos_iff.mp pos with ⟨ha,hb⟩|⟨ha,hb⟩
      · have A : (u:ℤ)=a := Int.natAbs_of_nonneg ha.le
        have B : (v:ℤ)=b := Int.natAbs_of_nonneg hb.le
        have h : (u,v)∈factors t n := Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨prod,hn.ne'⟩,
          Nat.modEq_iff_dvd.mpr (by push_cast; rwa [A,B])⟩
        exact ⟨(true,⟨(u,v),h⟩),Subtype.ext (Prod.ext A B)⟩
      · have A : (u:ℤ)= -a := Int.ofNat_natAbs_of_nonpos ha.le
        have B : (v:ℤ)= -b := Int.ofNat_natAbs_of_nonpos hb.le
        have h : (u,v)∈factors t n := Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨prod,hn.ne'⟩,
          Nat.modEq_iff_dvd.mpr (by push_cast; rw [A,B]; convert dvd_neg.mpr eq using 1; ring)⟩
        exact ⟨(false,⟨(u,v),h⟩),Subtype.ext
          (Prod.ext (by change -(u:ℤ)=a; omega) (by change -(v:ℤ)=b; omega))⟩
  rw [Nat.card_congr (ident t n ht),← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod]
  simp [Nat.card_eq_fintype_card]
private lemma divCount (t n : ℕ) : (factors t n).card=
    (n.divisors.filter (fun a ↦ a ≡ n/a [MOD 2*t])).card := by
  classical
  simp only [factors,← Nat.map_div_right_divisors,Finset.filter_map,Finset.card_map]; rfl
private abbrev cv (M : ℕ) (χ : DirichletCharacter ℂ M) :=
  LSeries.convolution (fun n : ℕ ↦ χ⁻¹ n) (fun n : ℕ ↦ χ n)
private lemma sumCoeff (t n : ℕ) (ht : 0 < t) :
    (∑ χ : DirichletCharacter ℂ (2*t),cv (2*t) χ n) =
      if n.Coprime (2*t) then ((factors t n).card:ℂ)*(2*t).totient else 0 := by
  classical
  let splitNormLevel : NeZero (2*t) := ⟨by positivity⟩
  simp only [cv,LSeries.convolution_def]; rw [Finset.sum_comm]
  by_cases h : n.Coprime (2*t)
  · rw [ite_eq_left h]
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal,
        if p.1 ≡ p.2 [MOD 2*t] then ((2*t).totient:ℂ) else 0 := by
          apply Finset.sum_congr rfl; intro p hp; have d := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have u := (ZMod.isUnit_iff_coprime ..).mpr (h.coprime_dvd_left (d ▸ dvd_mul_right ..))
          have E := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u ((p.2:ℕ):ZMod (2*t))
          have inv : Ring.inverse (p.1:ZMod (2*t))=(p.1:ZMod (2*t))⁻¹ := by
            apply u.mul_left_cancel; rw [Ring.mul_inverse_cancel _ u,ZMod.mul_inv_of_unit _ u]
          simpa only [MulChar.inv_apply,inv,ZMod.natCast_eq_natCast_iff] using E
      _ = _ := by simp [factors,Finset.sum_ite,nsmul_eq_mul]
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro p hp
    have d := (Nat.mem_divisorsAntidiagonal.mp hp).1; rw [← d,Nat.coprime_mul_iff_left] at h
    apply Finset.sum_eq_zero; intro χ _; by_cases a : p.1.Coprime (2*t)
    · rw [χ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr (fun b ↦ h ⟨a,b⟩)),mul_zero]
    · rw [(χ⁻¹).map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr a),zero_mul]
private def coeff (t n : ℕ) : ℂ := if n.Coprime (2*t) then Nat.card (sol t n) else 0
private lemma series (t : ℕ) (ht : 0 < t) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (coeff t) s (2/(2*t).totient*∑ χ : DirichletCharacter ℂ (2*t),
      LSeries (fun n : ℕ ↦ χ n) s*LSeries (fun n : ℕ ↦ (χ⁻¹) n) s) := by
  classical
  let M := 2*t; let splitSeriesLevel : NeZero M := ⟨by dsimp [M]; positivity⟩
  have v (χ : DirichletCharacter ℂ M) : LSeriesHasSum (cv M χ) s
      (LSeries (fun n : ℕ ↦ χ n) s*LSeries (fun n : ℕ ↦ (χ⁻¹) n) s) := by
    rw [mul_comm]
    exact ((χ⁻¹).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum.convolution
      (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  have eq : coeff t = (2/(M.totient:ℂ)) • ∑ χ : DirichletCharacter ℂ M,cv M χ := by
    ext n; simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,coeff]; rw [sumCoeff t n ht]
    by_cases h : n.Coprime M
    · have nz : n≠0 := by rintro rfl; change Nat.Coprime 0 (2*t) at h; simp at h
      rw [ite_eq_left h,ite_eq_left h,count t n ht (Nat.pos_of_ne_zero nz)]; push_cast
      have H : (M.totient:ℂ)≠0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by dsimp [M]; positivity)).ne'
      field_simp; ring
    · change ¬n.Coprime (2*t) at h; simp only [ite_eq_right h,mul_zero]
  rw [eq]; exact (LSeriesHasSum.sum (S:=Finset.univ) (fun χ _ ↦ v χ)).smul _
private lemma isotropy (n : ℤ) :
    ((∃ x y : ℚ,(x≠0 ∨ y≠0) ∧ x^2-n*y^2=0) ↔ IsSquare n) ∧
    ((∃ x y : ℤ,(x≠0 ∨ y≠0) ∧ x^2-n*y^2=0) ↔ IsSquare n) := by
  have q (x y : ℚ) (ne : x≠0 ∨ y≠0) (e : x^2-n*y^2=0) : IsSquare n := by
    have hy : y≠0 := by rintro rfl; simp at e; tauto
    apply Rat.isSquare_intCast_iff.mp; refine ⟨x/y,?_⟩; field_simp; linear_combination -e
  constructor
  · exact ⟨fun ⟨x,y,h,e⟩ ↦ q x y h e,
      fun ⟨a,e⟩ ↦ ⟨a,1,Or.inr one_ne_zero,by rw [e]; push_cast; ring⟩⟩
  · refine ⟨fun ⟨x,y,h,e⟩ ↦ q x y (by exact_mod_cast h) (by exact_mod_cast e),?_⟩
    rintro ⟨a,rfl⟩; exact ⟨a,1,Or.inr one_ne_zero,by ring⟩

/-- **Signed representations by split binary norm forms and their Dirichlet series.**
The form $x^2-Dy^2$ is isotropic over $\mathbb Q$, or over $\mathbb Z$, exactly when $D=t^2$ is a
square. Then $(x,y)\mapsto(u,v)=(x+ty,x-ty)$ identifies the integral representations of $n>0$ with
the pairs $uv=n$ with $u\equiv v\pmod{2t}$, signs included. Writing $r(n)$ for their number,
$\sum_{\gcd(n,2t)=1}r(n)n^{-s}$ is twice the average, over the Dirichlet characters $\chi$ modulo
$2t$, of $L(s,\chi)L(s,\chi^{-1})$, for $\operatorname{Re}s>1$.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 18, Example 1,
p. 222, with the split plane on p. 224,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=222>.
Clark states the isotropy criterion. The representation counts and character average are derived. -/
public theorem split_binary_norm_form_factor_pairs_and_lseries (t : ℕ) (ht : 0 < t) :
    let r (n : ℕ) := Nat.card {p : ℤ × ℤ // p.1^2-(t:ℤ)^2*p.2^2=n}
    (∀ n : ℤ, ((∃ x y : ℚ,(x≠0 ∨ y≠0) ∧ x^2-n*y^2=0) ↔ IsSquare n) ∧
      ((∃ x y : ℤ,(x≠0 ∨ y≠0) ∧ x^2-n*y^2=0) ↔ IsSquare n)) ∧
    (∀ u v : ℤ, (∃ x y : ℤ,x-t*y=u ∧ x+t*y=v) ↔ (2*(t:ℤ))∣v-u) ∧
    (∀ n : ℕ,0<n → r n=2*(n.divisors.filter (fun a ↦ a ≡ n/a [MOD 2*t])).card) ∧
    (∀ s : ℂ,1<s.re → LSeriesHasSum (fun n ↦ if n.Coprime (2*t) then (r n:ℂ) else 0) s
      (2/(2*t).totient*∑ χ : DirichletCharacter ℂ (2*t),
        LSeries (fun n : ℕ ↦ χ n) s*LSeries (fun n : ℕ ↦ (χ⁻¹) n) s)) ∧
    Nat.card {p : ℤ × ℤ // p.1^2-(2:ℤ)^2*p.2^2=65}=8 ∧
    Nat.card {p : ℤ × ℤ // p.1^2-(3:ℤ)^2*p.2^2=65}=0 := by
  refine ⟨isotropy,?_,fun n h ↦ (count t n ht h).trans (congrArg (2*·) (divCount t n)),
    series t ht,?_,?_⟩
  · intro u v; rw [inverse]; constructor
    · rintro ⟨x,y,h,k⟩; exact ⟨(x,y),Prod.ext h k⟩
    · rintro ⟨⟨x,y⟩,e⟩; exact ⟨x,y,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  · exact (count 2 65 (by decide) (by decide)).trans (by decide +kernel)
  · exact (count 3 65 (by decide) (by decide)).trans (by decide +kernel)

end
end MetaMathlibExt
