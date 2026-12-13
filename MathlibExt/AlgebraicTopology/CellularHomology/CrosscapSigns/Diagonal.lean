/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Coordinates
import Mathlib.Tactic

/-!
# Difference and parity coordinates on a primitive edge direction
-/

public section
namespace CellularHomology.CrosscapSigns
variable {J : Type} (v : J → ℤ) (a : J)

abbrev diagonalRead : (J → ℤ) →+ (Away a → ℤ) × ZMod 2 := AddMonoidHom.mk'
  (fun x => (fun i => x i - x a * v i, (x a : ZMod 2))) (by
    intro x y; apply Prod.ext
    · ext i; change x i + y i - (x a + y a) * v i = (x i - x a * v i) + (y i - y a * v i); ring
    · exact Int.cast_add ..)

lemma diagonal_onto (ha : v a = 1) : Function.Surjective (diagonalRead v a) := by
  classical
  rintro ⟨u, r⟩; obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  let x (i : J) := pad a u i + b * v i
  have h : x a = b := by simp [x, pad, ha]
  refine ⟨x, Prod.ext (funext fun i => ?_) ?_⟩
  · change x i - x a * v i = u i; rw [h]; simp [x, pad, i.property]
  · change (x a : ZMod 2) = _; rw [h]

/-- **A primitive edge vector doubled imposes one parity relation.**
Let an integral vector $v$ have coordinate one at $a$. The free difference coordinates
$x_i-x_av_i$ for $i\ne a$ and the residue $x_a\bmod 2$ give a surjection whose kernel is
exactly the multiples of $2v$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the surface orientation coefficients. This auxiliary
coordinate formula for nonorientation sign characters is derived here. -/
lemma diagonal_zero (ha : v a = 1) (x : J → ℤ) : diagonalRead v a x = 0 ↔
    ∃ t : ℤ, ∀ i, x i = (2*t) * v i := by
  constructor
  · intro h; have hz : (x a : ZMod 2) = 0 := congrArg Prod.snd h
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
    refine ⟨t, fun i => ?_⟩; by_cases hi : i = a
    · subst i; rw [ha, mul_one]; exact ht
    · have e := congrFun (congrArg Prod.fst h) ⟨i, hi⟩
      change x i - x a * v i = 0 at e; rw [sub_eq_zero] at e; rw [e, ht]; rfl
  · rintro ⟨t, ht⟩; apply Prod.ext
    · ext i; change x i - x a * v i = 0; rw [ht i, ht a, ha, mul_one, sub_self]
    · change (x a : ZMod 2) = 0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨t, (ht a).trans (by rw [ha, mul_one]; rfl)⟩

end CellularHomology.CrosscapSigns
