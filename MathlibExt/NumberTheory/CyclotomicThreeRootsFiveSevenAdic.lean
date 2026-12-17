/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The third cyclotomic equation over the five-adic and seven-adic integers

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Midterm II solutions](http://www.fen.bilkent.edu.tr/~franz/nt/mid2a.pdf),
  Spring 2005, problem 8, p. 3.
-/

namespace MetaMathlibExt
open Polynomial PadicInt

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma exists_root : ∃ z : ℤ_[7], z^2+z+1=0 := by
  let F : Polynomial ℤ := X^2+X+1
  have hev (z : ℤ_[7]) : aeval z F=z^2+z+1 := by simp [F]
  have hd : aeval (2:ℤ_[7]) (derivative F)=5 := by
    have he : aeval (2:ℤ_[7]) (derivative F)=aeval (2:ℤ_[7]) (2:Polynomial ℤ)*2+1 := by
      simp [F,derivative_pow]
    rw [he,map_ofNat]; norm_num
  have hr : aeval (2:ℤ_[7]) F=7 := by rw [hev]; norm_num
  have hn : ‖(5:ℤ_[7])‖=1 := (norm_natCast_eq_one_iff (p:=7) (n:=5)).mpr (by decide)
  have h7 : ‖(7:ℤ_[7])‖<1 := (norm_natCast_lt_one_iff (p:=7) (n:=7)).mpr (dvd_refl _)
  obtain ⟨z,h,_,_,_⟩ := hensels_lemma (F := F) (a := (2:ℤ_[7]))
    (by rw [hr,hd,hn,one_pow]; exact h7)
  exact ⟨z,(hev z).symm.trans h⟩

/-- **The third cyclotomic equation over the five-adic and seven-adic integers.**
The polynomial $X^2+X+1$ has no root among the $5$-adic integers. Its two roots among the
$7$-adic integers are $2$ and $4$ modulo $7$, respectively, and are $30$ and $18$ modulo $49$.
The reductions are taken by the canonical residue maps on the respective rings of integers.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Midterm II solutions](http://www.fen.bilkent.edu.tr/~franz/nt/mid2a.pdf),
problem 8, p. 3, rules out a five-adic root, identifies the two seven-adic lifts, and computes
$30$ modulo $49$ for the first. The residue $18$ for the second root is derived here. -/
public theorem cyclotomic_three_roots_five_seven_adic :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ x : ℤ_[5], x^2+x+1≠0) ∧ ∃ a b : ℤ_[7], a≠b ∧
      toZModPow 1 a=2 ∧ toZModPow 1 b=4 ∧ toZModPow 2 a=30 ∧ toZModPow 2 b=18 ∧
      ∀ x : ℤ_[7], x^2+x+1=0 ↔ x=a ∨ x=b := by
  constructor
  · intro x h; have hh := congrArg (toZMod (p := 5)) h
    simp only [map_add,map_pow,map_one,map_zero] at hh
    exact (show ∀ t : ZMod 5, t^2+t+1≠0 by decide) _ hh
  obtain ⟨z,hz⟩ := exists_root
  let w := -1-z
  have hw : w^2+w+1=0 := by dsimp [w]; linear_combination hz
  have all_roots (x : ℤ_[7]) : x^2+x+1=0 ↔ x=z ∨ x=w := by
    constructor
    · intro h; have H : (x-z)*(x-w)=0 := by dsimp [w]; linear_combination h-hz
      simpa only [mul_eq_zero,sub_eq_zero] using H
    · rintro (rfl|rfl) <;> assumption
  let f := toZModPow (p:=7) 2
  let g := toZModPow (p:=7) 1
  have red (u : ℤ_[7]) : (f u).cast=g u := cast_toZModPow 1 2 (by decide) u
  have hz' := congrArg f hz; simp only [map_add,map_pow,map_one,map_zero] at hz'
  have hw' : f w= -1-f z := by dsimp [w]; simp
  change ∃ a b : ℤ_[7], a≠b ∧ g a=2 ∧ g b=4 ∧ f a=30 ∧ f b=18 ∧
    ∀ x : ℤ_[7], x^2+x+1=0 ↔ x=a ∨ x=b
  rcases (show ∀ t : ZMod (7^2), t^2+t+1=0 → t=30 ∨ t=18 by decide +kernel) (f z) hz' with h|h
  · have hw2 : f w=18 := by rw [hw',h]; decide
    have hne : z≠w := fun e ↦
      (by decide : (30:ZMod (7^2))≠18) (h.symm.trans ((congrArg f e).trans hw2))
    exact ⟨z,w,hne,by rw [← red,h]; decide,by rw [← red,hw2]; decide,h,hw2,all_roots⟩
  · have hw2 : f w=30 := by rw [hw',h]; decide
    have hne : w≠z := fun e ↦
      (by decide : (30:ZMod (7^2))≠18) (hw2.symm.trans ((congrArg f e).trans h))
    exact ⟨w,z,hne,by rw [← red,hw2]; decide,by rw [← red,h]; decide,hw2,h,
      fun x ↦ (all_roots x).trans or_comm⟩

end MetaMathlibExt
