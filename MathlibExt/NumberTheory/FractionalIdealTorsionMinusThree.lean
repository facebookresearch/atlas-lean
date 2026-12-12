/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Order three among the fractional ideals of a nonmaximal order

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §2, Exercise 37, p. 27.
-/

namespace MetaMathlibExt
private abbrev R := Zsqrtd (-3)
private instance fitmtInst1 : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    have H := congrArg Zsqrtd.norm h; rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at H
    exact (mul_eq_zero.mp H).imp (Zsqrtd.norm_eq_zero_iff (by decide) _).mp
      (Zsqrtd.norm_eq_zero_iff (by decide) _).mp
private instance fitmtInst2 : IsDomain R := NoZeroDivisors.to_isDomain _

/-- **A nonintegral principal fractional ideal of order three.**
In $R=\mathbb Z[\sqrt{-3}]$, let $x=(1+\sqrt{-3})/2$ in the fraction field of $R$.
The principal fractional ideal $I=xR$ is not contained in $R$, but $I^3=R$, and its
multiplicative order among fractional ideals is exactly three.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§2, Exercise 37, p. 27. -/
public theorem minus_three_fractional_ideal_order_three :
    let A := Zsqrtd (-3)
    let K := FractionRing A
    ∃ x : K, 2*x = algebraMap A K (⟨1,1⟩ : A) ∧
      let I := FractionalIdeal.spanSingleton (nonZeroDivisors A) x
      ¬ I ≤ 1 ∧ I^3 = 1 ∧ orderOf I = 3 := by
  let K := FractionRing R; let t := algebraMap R K (⟨1,1⟩ : R); let x := t/2
  let I := FractionalIdeal.spanSingleton (nonZeroDivisors R) x
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have he : 2*x=t := by dsimp [x]; field_simp
  have hni : ¬I ≤ 1 := by
    intro H; obtain ⟨a,ha⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors R)).mp
      (H (FractionalIdeal.mem_spanSingleton_self _ x))
    have h : (2:R)*a=⟨1,1⟩ := by
      apply IsFractionRing.injective R K; rw [map_mul,map_ofNat,ha]; exact he
    have hh := congrArg Zsqrtd.im h; change 2*a.im+0*a.re=1 at hh; omega
  have ht : t^3 = -8 := by
    have h : (⟨1,1⟩ : R)^3 = -8 := by decide
    simpa only [t,map_pow,map_neg,map_ofNat] using congrArg (algebraMap R K) h
  have hx : x^3 = -1 := by dsimp [x]; rw [div_pow,ht]; norm_num
  have hI : I^3 = 1 := by
    dsimp only [I]; rw [← map_pow,hx]
    rw [← map_one (FractionalIdeal.spanSingleton (nonZeroDivisors R) (P := K))]
    ext y; simp only [FractionalIdeal.mem_spanSingleton,smul_neg]
    constructor <;> rintro ⟨a,rfl⟩ <;> exact ⟨-a,by simp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨x,he,hni,hI,orderOf_eq_prime hI (fun h ↦ hni h.le)⟩

end MetaMathlibExt
