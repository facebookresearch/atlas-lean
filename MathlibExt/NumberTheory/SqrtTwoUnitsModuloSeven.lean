/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The principal congruence subgroup at seven in the real quadratic ring of radicand two

A unit congruent to one has norm one. The positive fundamental Pell solution is $3+2\sqrt2$.
Reduction at the two roots of two modulo seven detects the sign and the exponent.

## References

* K. Conrad, *The congruence subgroup problem for units*, Example 5, pp. 3–4,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/chevalleyunit.pdf>.
-/

namespace Zsqrtd

private abbrev R := Zsqrtd 2
private instance stumsInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private def ep : Rˣ := ⟨⟨1,1⟩,⟨-1,1⟩,by decide,by decide⟩
private def fu := Pell.Solution₁.mk (d := 2) 3 2 (by decide)
private lemma fundamental : Pell.IsFundamental fu := by
  refine ⟨by decide,by decide,?_⟩; intro t ht; change 3 ≤ t.x
  by_contra! H; have hx : t.x = 2 := by omega
  have he := t.prop; rw [hx] at he; omega

private def r3 : R →+* F := lift ⟨3,by decide⟩
private def r4 : R →+* F := lift ⟨4,by decide⟩
private abbrev U3 := Units.map r3.toMonoidHom
private abbrev U4 := Units.map r4.toMonoidHom
private lemma residue (u : Rˣ) : ((u.val.re : F) = 1 ∧ (u.val.im : F) = 0) ↔
    U3 u = 1 ∧ U4 u = 1 := by
  simp only [Units.ext_iff,Units.coe_map,Units.val_one]
  change _ ↔ (u.val.re : F) + u.val.im*3 = 1 ∧ (u.val.re : F) + u.val.im*4 = 1
  constructor
  · rintro ⟨h,k⟩; simp [h,k]
  · rintro ⟨h,k⟩; constructor <;> grind only

private lemma units_iff (u : Rˣ) : ((u.val.re : F) = 1 ∧ (u.val.im : F) = 0) ↔
    ∃ k : ℤ, u = (ep^6)^k := by
  constructor
  · intro h
    have hn := Int.isUnit_iff.mp ((isUnit_iff_norm_isUnit u.val).mp u.isUnit)
    have hn1 : u.val.norm = 1 := by
      rcases hn with he | he
      · exact he
      · exfalso; apply (by decide : (1 : F) ≠ -1)
        simpa [norm_def,h.1,h.2] using congrArg (fun x : ℤ ↦ (x:F)) he
    let t : Pell.Solution₁ 2 := ⟨u.val,norm_eq_one_iff_mem_unitary.mp hn1⟩
    let g : Pell.Solution₁ 2 →* Rˣ := Unitary.toUnits
    have ht : g t = u := Units.ext rfl
    have he : g fu = ep^2 := Units.ext (by decide +kernel)
    have hne (a : Pell.Solution₁ 2) : g (-a) = -g a := Units.ext rfl
    obtain ⟨m,hm | hm⟩ := fundamental.eq_zpow_or_neg_zpow t
    · have H := congrArg g hm; rw [ht,map_zpow,he] at H
      have h3 := ((residue u).mp h).1; rw [H,map_zpow] at h3
      have ho : orderOf (U3 (ep^2)) = 3 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
      have hd := orderOf_dvd_iff_zpow_eq_one.mpr h3; rw [ho] at hd
      obtain ⟨k,hk⟩ := hd; refine ⟨k,?_⟩
      rw [H,hk,zpow_mul]; congr 1
    · have H := congrArg g hm; rw [ht,hne,map_zpow,he] at H
      have H' : U3 u = -(U3 (ep^2))^m := by
        rw [H]; apply Units.ext; change r3 (-_) = _; rw [map_neg]; congr 1
        exact congrArg Units.val (map_zpow U3 (ep^2) m)
      have hh' := ((residue u).mp h).1; rw [H'] at hh'
      have hpow := congrArg (fun x : Fˣ ↦ x^3) hh'
      rw [neg_pow,show Odd 3 by decide |>.neg_one_pow,← zpow_natCast,← zpow_mul,
        mul_comm m, zpow_mul, zpow_natCast,show (U3 (ep^2))^3=1 by decide +kernel] at hpow
      exfalso; apply (by decide +kernel : (-1 : Fˣ) ≠ 1); simpa using hpow
  · rintro ⟨k,rfl⟩; apply (residue _).mpr
    rw [map_zpow,map_zpow,show U3 (ep^6) = 1 by decide +kernel,
      show U4 (ep^6) = 1 by decide +kernel,one_zpow]; simp

/-- **Units congruent to one modulo seven in the square-root-of-two ring.**
In $R=\mathbb Z[\sqrt2]$ let $\varepsilon=1+\sqrt2$, a unit with inverse $-1+\sqrt2$.
A unit $u=a+b\sqrt2$ of $R$ has $a\equiv1$ and $b\equiv0$ modulo seven if and only if
$u=(\varepsilon^6)^k$ for some integer $k$. Thus these units are squares and are positive
in the real embedding with $\sqrt2>0$.

Source: K. Conrad, *The congruence subgroup problem for units*, Example 5, pp. 3–4,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/chevalleyunit.pdf>. The exact subgroup
formulation is derived here from the residue calculation. -/
public theorem sqrt_two_mod_seven_units (u : (Zsqrtd 2)ˣ) :
    let ε : (Zsqrtd 2)ˣ := ⟨⟨1,1⟩,⟨-1,1⟩,by decide,by decide⟩
    ((u.val.re : ZMod 7) = 1 ∧ (u.val.im : ZMod 7) = 0) ↔ ∃ k : ℤ, u = (ε^6)^k := units_iff u

end Zsqrtd
