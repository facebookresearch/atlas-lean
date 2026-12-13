/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Four symmetric readings pin an uncalibrated Cauchy peak unless it is centered.**
Choose two distinct positive radii and read the intensity at both signs of each radius.
A single Cauchy line has unknown real center, positive squared half-width, positive gain
and arbitrary additive floor. The gain absorbs the density's width normalization. With
any nonzero center, agreement at those four settings pins all four parameters. For a
centered peak, on the other hand, every prescribed positive squared width can fit all four
readings at that same center after changing the gain and floor. The zero center is a
physical degeneracy, not a choice between two reflected off-center fits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.1, p. 660, displays the density of a Cauchy prior.
Proved here: the four-probe calibration criterion with an unmeasured intensity floor.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_cauchy_floor_exception (a b : ℝ) (radii : 0 < a ∧ a < b) :
    let F := fun h s g c x : ℝ => c+g/((x-h)^2+s)
    (∀ h s g c H S G C : ℝ,0<s → 0<S → 0<g → 0<G → h≠0 →
      (∀ x∈({-a,a,-b,b} : Set ℝ),F h s g c x=F H S G C x) → h=H ∧ s=S ∧ g=G ∧ c=C) ∧
      ∀ s S g c : ℝ,0<s → 0<S → 0<g → ∃ G>0,∃ C,∀ x∈({-a,a,-b,b} : Set ℝ),
        F 0 s g c x=F 0 S G C x := by
  intro F; obtain ⟨ap,ab⟩ := radii; have bp := ap.trans ab
  let Q := fun h s x : ℝ => (x-h)^2+s
  have den h s x (sp : 0<s) : 0<Q h s x := add_pos_of_nonneg_of_pos (sq_nonneg _) sp
  constructor
  · intro h s g c H S G C sp Sp gp Gp hn all
    let D := c-C
    have cross x (hx : x∈({-a,a,-b,b}:Set ℝ)) :
        D*(Q h s x*Q H S x)+g*Q H S x-G*Q h s x=0 := by
      have e:=all x hx; change c+g/Q h s x=C+G/Q H S x at e
      field_simp [(den h s x sp).ne',(den H S x Sp).ne'] at e; dsimp only [D]; linear_combination e
    have odd x (xp : 0<x) (hx : x=a ∨ x=b) :
        D*((h+H)*x^2+h*(H^2+S)+H*(h^2+s))+g*H-G*h=0 := by
      have pos := cross x (by rcases hx with rfl|rfl <;> simp)
      have neg := cross (-x) (by rcases hx with rfl|rfl <;> simp)
      dsimp only [Q] at neg pos; apply mul_left_cancel₀ xp.ne'; linear_combination (neg-pos)/4
    have even x (hx : x=a ∨ x=b) (d : D=0) : g*(x^2+H^2+S)=G*(x^2+h^2+s) := by
      have pos := cross x (by rcases hx with rfl|rfl <;> simp)
      have neg := cross (-x) (by rcases hx with rfl|rfl <;> simp)
      rw [d] at pos neg; dsimp only [Q] at neg pos; linear_combination (neg+pos)/2
    have ea := odd a ap (Or.inl rfl); have eb := odd b bp (Or.inr rfl)
    have sep : b^2-a^2≠0 := by nlinarith only [mul_pos (sub_pos.mpr ab) (add_pos bp ap)]
    have z : D*(h+H)*(b^2-a^2)=0 := by linear_combination eb-ea
    have d : D=0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right sep) with hit|rev; · exact hit
      have contrast h s g c (sp : 0<s) :
          (F h s g c a-F h s g c (-a))*(Q h s a*Q h s (-a))=4*a*g*h := by
        change ((c+g/Q h s a)-(c+g/Q h s (-a)))*(Q h s a*Q h s (-a))=_
        field_simp [(den h s a sp).ne',(den h s (-a) sp).ne']; dsimp only [Q]; ring
      have s1:=contrast h s g c sp; have s2:=contrast H S G C Sp
      rw [all a (by simp),all (-a) (by simp)] at s1
      let v:= F H S G C a-F H S G C (-a)
      change v*_=4*a*g*h at s1; change v*_=4*a*G*H at s2
      have cancel : h*(g*(Q H S a*Q H S (-a))+G*(Q h s a*Q h s (-a)))=0 := by
        apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) ap).ne'
        linear_combination -(Q H S a*Q H S (-a))*s1+(Q h s a*Q h s (-a))*s2+
          4*a*G*(Q h s a*Q h s (-a))*rev
      exact ((mul_ne_zero hn (add_pos (mul_pos gp (mul_pos (den H S a Sp) (den H S (-a) Sp)))
        (mul_pos Gp (mul_pos (den h s a sp) (den h s (-a) sp)))).ne') cancel).elim
    have va:=even a (Or.inl rfl) d; have vb:=even b (Or.inr rfl) d
    have gain : g=G := by apply mul_right_cancel₀ sep; linear_combination vb-va
    subst G; rw [d,zero_mul,zero_add] at ea
    have loc : H=h := by apply mul_left_cancel₀ gp.ne'; linarith only [ea]
    subst H; have width : s=S := by apply mul_left_cancel₀ gp.ne'; linear_combination -va
    exact ⟨rfl,width,rfl,sub_eq_zero.mp d⟩
  · intro s S g c sp Sp gp
    let G:=g*((a^2+S)*(b^2+S))/((a^2+s)*(b^2+s))
    have Gp : 0<G := by dsimp only [G]; positivity
    let C:=c+g/(a^2+s)-G/(a^2+S)
    have read x (hx : x=a ∨ x=b) : F 0 s g c x=F 0 S G C x := by
      dsimp only [F,C,G]; simp only [sub_zero]; rcases hx with rfl|rfl <;> field_simp <;> ring
    refine ⟨G,Gp,C,?_⟩; intro x hx; rcases hx with h|h|h|h
    · rw [h]; simpa [F] using read a (Or.inl rfl)
    · rw [h]; exact read a (Or.inl rfl)
    · rw [h]; simpa [F] using read b (Or.inr rfl)
    · rw [h]; exact read b (Or.inr rfl)

end InformationTheory
