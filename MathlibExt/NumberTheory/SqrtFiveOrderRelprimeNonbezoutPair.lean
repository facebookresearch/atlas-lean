/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Relatively prime elements of a quadratic order that are not Bézout coprime -/

namespace MetaMathlibExt
private abbrev R := Zsqrtd 5
private abbrev s : R := ⟨1,1⟩
private abbrev t : R := ⟨1,-1⟩

private lemma no_two (a : R) : a.norm.natAbs≠2 := by
  rintro H; rcases Int.natAbs_eq_iff.mp H with E|E
  all_goals
    rw [Zsqrtd.norm_def] at E
    have V := congrArg (fun z : ℤ ↦ (z:ZMod 5)) E
    push_cast at V
    revert V; generalize (a.re:ZMod 5)=x; generalize (a.im:ZMod 5)=y
    revert x y; decide +kernel

private lemma two_irred : Irreducible (2:R) := by
  apply irreducible_iff.mpr
  refine ⟨by rw [Zsqrtd.isUnit_iff_norm_isUnit,Int.isUnit_iff]; decide,?_⟩
  intro a b E
  have M := congrArg (fun z : R ↦ z.norm.natAbs) E
  rw [Zsqrtd.norm_mul,Int.natAbs_mul] at M
  change 4=a.norm.natAbs*b.norm.natAbs at M
  rw [Zsqrtd.isUnit_iff_norm_isUnit,Zsqrtd.isUnit_iff_norm_isUnit,Int.isUnit_iff_natAbs_eq,
    Int.isUnit_iff_natAbs_eq]
  have D : a.norm.natAbs∣4 := ⟨_,M⟩
  have H := (show ∀ i : Fin 5, i.val∣4 → i.val=1 ∨ i.val=2 ∨ i.val=4 by decide)
    ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) D)⟩ D
  rcases H with A|A|A
  · exact Or.inl A
  · exact False.elim (no_two _ A)
  · change a.norm.natAbs=4 at A; rw [A] at M; right; omega

private lemma not_two (b : R) (h : b.re = 1) : ¬(2:R)∣b := by
  rintro ⟨x,X⟩; have L := congrArg Zsqrtd.re X
  change b.re=2*x.re+5*0*x.im at L; omega

/-- **Relatively prime elements of the square-root-five order need not satisfy Bézout.**
Work in the order $\mathbb Z[\sqrt5]$ (not the maximal order $\mathbb Z[(1+\sqrt5)/2]$), and let
$a=1+\sqrt5$ and $b=1-\sqrt5$. The only common divisors of $2$ and $a$ are units, but there are
no $x,y\in\mathbb Z[\sqrt5]$ with $2x+ay=1$. Moreover $2$ divides $ab$ but does not divide $b$,
and $2$ and $a$ both divide $4$ but $2a$ does not divide $4$.

Source: K. Conrad, [*Quadratic integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/quadratic-integers.pdf),
Example 3.14, p. 7, with Example 3.11, p. 6. -/
public theorem sqrt_five_order_relprime_nonbezout_pair :
    let a : Zsqrtd 5 := ⟨1, 1⟩; let b : Zsqrtd 5 := ⟨1, -1⟩
    IsRelPrime 2 a ∧ ¬IsCoprime 2 a ∧ (2 : Zsqrtd 5) ∣ a * b ∧ ¬(2 : Zsqrtd 5) ∣ b ∧
      (2 : Zsqrtd 5) ∣ 4 ∧ a ∣ 4 ∧ ¬(2 * a) ∣ 4 := by
  have rel : IsRelPrime (2:R) s := two_irred.isRelPrime_iff_not_dvd.mpr (not_two s rfl)
  have non : ¬IsCoprime (2:R) s := by
    let g : R →+* ZMod 2 := Zsqrtd.lift ⟨1,by decide⟩
    intro C; obtain ⟨x,y,H⟩ := C.map g
    have A : g 2=0 := by decide +kernel
    have B : g s=0 := by decide +kernel
    rw [A,B,mul_zero,mul_zero,add_zero] at H; exact zero_ne_one H
  have neg : ¬(2*s)∣(4:R) := by
    rintro ⟨z,Z⟩
    have A := congrArg Zsqrtd.re Z; have B := congrArg Zsqrtd.im Z
    change 4=(2*1+5*0*1)*z.re+5*(2*1+0*1)*z.im at A
    change 0=(2*1+5*0*1)*z.im+(2*1+0*1)*z.re at B
    omega
  exact ⟨rel,non,⟨-2,by decide⟩,not_two t rfl,⟨2,by decide⟩,⟨-t,by decide⟩,neg⟩

end MetaMathlibExt
