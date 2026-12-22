/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A squared ideal in the nonmaximal Gaussian order

Use coordinates $a+b\sqrt{-4}$, embedded as $a+2bi$ in the Gaussian integers. The ideal
$[2,2\sqrt{-4}]$ consists of the elements with even real coordinate. Its square is cut out by
two congruences, one modulo four and one modulo two, so the additive quotient has eight
elements.
-/

namespace MathlibExt.NumberTheory
private abbrev O := Zsqrtd (-4)
private def lattice (r t : ℕ) (h₁ : (r : ℤ) ∣ -4 * (t : ℤ)) (h₂ : t ∣ r) : Ideal O where
  carrier := {z | (r:ℤ) ∣ z.re ∧ (t:ℤ) ∣ z.im}
  zero_mem' := ⟨dvd_zero _,dvd_zero _⟩
  add_mem' := fun ha hb ↦ ⟨dvd_add ha.1 hb.1,dvd_add ha.2 hb.2⟩
  smul_mem' a z hz := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hz
    change _ ∣ a.re*z.re+(-4)*a.im*z.im ∧ _ ∣ a.re*z.im+a.im*z.re
    obtain ⟨c,hc⟩ := h₁; have ht : (t:ℤ) ∣ r := by exact_mod_cast h₂
    obtain ⟨d,hd⟩ := ht; rw [hu,hv]; constructor
    · exact ⟨a.re*u+c*a.im*v,by linear_combination a.im*v*hc⟩
    · exact ⟨a.re*v+a.im*d*u,by linear_combination a.im*u*hd⟩
private def reduce (r t : ℕ) : O →+ ZMod r × ZMod t where
  toFun z := (z.re,z.im)
  map_zero' := by simp
  map_add' _ _ := by simp
private lemma size (r t : ℕ) [NeZero r] [NeZero t] (h₁ : (r : ℤ) ∣ -4 * (t : ℤ)) (h₂ : t ∣ r) :
    Nat.card (O ⧸ lattice r t h₁ h₂) = r*t := by
  let f := reduce r t
  have ker : (lattice r t h₁ h₂).toAddSubgroup=f.ker := by
    ext z; change (_ ∣ _ ∧ _ ∣ _) ↔ ((z.re : ZMod r),(z.im : ZMod t))=0
    simp [Prod.ext_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have onto : Function.Surjective f := fun z ↦ ⟨⟨z.1.val,z.2.val⟩,by ext <;> simp [f,reduce]⟩
  change Nat.card (O ⧸ (lattice r t h₁ h₂).toAddSubgroup) = _
  rw [ker,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv]
  simp

/-- **The ideal $[2,2\sqrt{-4}]$ of $\mathbb Z[\sqrt{-4}]$ has index two and its square has index
eight.**
There are an injective ring map $j:\mathbb Z[\sqrt{-4}]\to\mathbb Z[i]$ with
$j(a+b\sqrt{-4})=a+2bi$, whose range is the set of Gaussian integers with even imaginary part,
and an ideal $I$ of $\mathbb Z[\sqrt{-4}]$ such that $a+b\sqrt{-4}\in I$ exactly when $a$ is even
and $a+b\sqrt{-4}\in I^2$ exactly when $4\mid a$ and $b$ is even. The quotient ring
$\mathbb Z[\sqrt{-4}]/I$ has $2$ elements and $\mathbb Z[\sqrt{-4}]/I^2$ has $8$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 18, §18.2,
Warning 18.5 (the worked example before Corollary 18.6), p. 3,
<https://math.mit.edu/classes/18.783/2017/LectureNotes18.pdf>. -/
public theorem gaussian_order_ideal_square_norm_defect :
    ∃ (j : Zsqrtd (-4) →+* Zsqrtd (-1)) (I : Ideal (Zsqrtd (-4))),
      Function.Injective j ∧ (∀ z, (j z).re=z.re ∧ (j z).im=2*z.im) ∧
      (∀ z, z ∈ j.range ↔ Even z.im) ∧ (∀ z, z ∈ I ↔ Even z.re) ∧
      (∀ z, z ∈ I^2 ↔ 4 ∣ z.re ∧ Even z.im) ∧
      Nat.card (Zsqrtd (-4) ⧸ I)=2 ∧ Nat.card (Zsqrtd (-4) ⧸ I^2)=8 := by
  let j : O →+* Zsqrtd (-1) := {
    toFun z := ⟨z.re,2*z.im⟩
    map_one' := by decide
    map_zero' := by decide
    map_add' a b := by ext <;> dsimp; ring
    map_mul' a b := by ext <;> dsimp <;> ring }
  let I := lattice 2 1 (by decide) (by decide)
  let J := lattice 4 2 (by decide) (by decide)
  have hi (z : O) : z ∈ I ↔ 2 ∣ z.re := by change (_ ∣ _ ∧ (1:ℤ) ∣ _) ↔ _; simp
  have hj (z : O) : z ∈ J ↔ 4 ∣ z.re ∧ 2 ∣ z.im := Iff.rfl
  have square : I^2=J := by
    rw [sq]; apply le_antisymm
    · apply Ideal.mul_le.mpr; intro x hx y hy
      obtain ⟨u,hu⟩ := (hi x).mp hx; obtain ⟨v,hv⟩ := (hi y).mp hy
      rw [hj,Zsqrtd.re_mul,Zsqrtd.im_mul,hu,hv]
      exact ⟨⟨u*v-x.im*y.im,by ring⟩,⟨u*y.im+x.im*v,by ring⟩⟩
    · intro z hz; obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (hj z).mp hz
      let w : O := ⟨0,1⟩
      have two : (2:O) ∈ I := by apply (hi _).mpr; decide
      have ω : w ∈ I := by apply (hi _).mpr; exact dvd_zero _
      have h := add_mem ((I*I).mul_mem_left (a:O) (Ideal.mul_mem_mul two two))
        ((I*I).mul_mem_left (b:O) (Ideal.mul_mem_mul two ω))
      convert h using 1; ext <;> simp [w,ha,hb] <;> ring
  refine ⟨j,I,?_,fun _ ↦ ⟨rfl,rfl⟩,?_,fun z ↦ (hi z).trans even_iff_two_dvd.symm,?_,?_,?_⟩
  · intro a b h; have e := congrArg (fun z : Zsqrtd (-1) ↦ z.im) h; apply Zsqrtd.ext
    · exact congrArg (fun z : Zsqrtd (-1) ↦ z.re) h
    · change 2*a.im=2*b.im at e; omega
  · intro z; constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.im,by change 2*x.im=_; ring⟩
    · rintro ⟨k,hk⟩; refine ⟨⟨z.re,k⟩,?_⟩; apply Zsqrtd.ext
      · rfl
      · change 2*k=z.im; omega
  · intro z; rw [square,hj,even_iff_two_dvd]
  · exact size 2 1 _ _
  · rw [square]; exact size 4 2 _ _

end MathlibExt.NumberTheory
