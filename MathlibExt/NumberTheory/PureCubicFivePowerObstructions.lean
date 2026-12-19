/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Excluded roots of a unit in the pure cubic field of radicand five

## References

* Keith Conrad, *The splitting field of X³−5 over ℚ*, Theorem 2.
-/

open Polynomial
namespace AdjoinRoot

/-- **A pure cubic unit is neither a fifth power nor a seventh power.**
In the monic presentation of $\mathbb Z[\sqrt[3]{5}]$, put $u=41+24\theta+14\theta^2$.
Its inverse is $1-4\theta+2\theta^2$. Reducing the generator to $3$ modulo $11$ or
$-7$ modulo $29$ sends $u$ to eight, which excludes the respective powers.

Source: Keith Conrad, [*The splitting field of X³−5 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw5.pdf), pp. 1–2 and the proof of Theorem 2 on p. 4. The common residue value eight is calculated here. -/
public theorem pure_cubic_five_unit_power_obstructions :
    let f : ℤ[X] := X^3-C 5; let R := AdjoinRoot f; let θ := root f
    let u := 41+24*θ+14*θ^2; let v := 1-4*θ+2*θ^2
    u*v=1 ∧ IsUnit u ∧ ∃ (r : R →+* ZMod 11) (s : R →+* ZMod 29),
      r θ=3 ∧ s θ= -7 ∧ r u=8 ∧ s u=8 ∧
      (¬∃ x : R, x^5=u) ∧ ¬∃ x : R, x^7=u := by
  intro f R θ u v
  have rel : θ^3=5 := by have h := eval₂_root f; simpa [f,sub_eq_zero] using h
  have inv : u*v=1 := by dsimp [u,v]; linear_combination (28*θ-8)*rel
  let r : R →+* ZMod 11 := lift (Int.castRingHom _) 3 (by
    suffices (22:ZMod 11)=0 by simpa [f] using this
    decide)
  let s : R →+* ZMod 29 := lift (Int.castRingHom _) (-7) (by
    suffices (-7:ZMod 29)^3=5 by simpa [f,sub_eq_zero] using this
    decide)
  have hr : r θ=3 := lift_root ..
  have hs : s θ= -7 := lift_root ..
  have ur : r u=8 := by simp only [u,map_add,map_mul,map_pow,map_ofNat,hr]; decide
  have us : s u=8 := by simp only [u,map_add,map_mul,map_pow,map_ofNat,hs]; decide
  refine ⟨inv,⟨⟨u,v,inv,(mul_comm v u).trans inv⟩,rfl⟩,r,s,hr,hs,ur,us,?_,?_⟩
  · rintro ⟨x,h⟩; have H := congrArg r h; rw [map_pow,ur] at H
    exact (by decide : ∀ x : ZMod 11, x^5≠8) _ H
  · rintro ⟨x,h⟩; have H := congrArg s h; rw [map_pow,us] at H
    exact (by decide : ∀ x : ZMod 29, x^7≠8) _ H

end AdjoinRoot
