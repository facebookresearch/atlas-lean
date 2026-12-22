/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Factors

/-!
# The mod-two connecting cochain producing the mixed product class
-/

public section
namespace MooreCup

variable {R : Type*} [CommRing R] {k : R}

@[expose] def halfBase (x : V R) : V R | .u => x .b | _ => 0

@[expose] def half (x : Co k) : Co k
  | .pt => halfBase (x .pt) | .c => halfBase (x .c) | .v => halfBase (x .v) + parity (x .c)

lemma twice_half (x : Co k) : d x = half x + half x := by
  funext j i; cases j <;> cases i <;> simp [d,half,halfBase,differential,baseD,parity,add_entry]
  all_goals ring

lemma half_closed (x : Co k) : d (half x) = 0 := by
  funext j i; cases j <;> cases i <;> simp [d,half,halfBase,differential,baseD,parity,zero_entry]
  ring

variable (k : ℤ)

@[expose] def red (x : Co k) : Co (k : ZMod 2) := fun j i => (x j i : ZMod 2)

lemma half_red (x : Co k) : red k (half x) = half (red k x) := by
  funext j i; cases j <;> cases i <;> simp [red,half,halfBase,parity]

private def lift₂ (x : Co (k : ZMod 2)) : Co k := fun j i => (x j i).val

private lemma lift₂_read (x : Co (k : ZMod 2)) : red k (lift₂ k x) = x := by
  funext j i; simp [red,lift₂]

private lemma sameLift (x y : Co k) (h : red k x = red k y) :
    classOf k ⟨half x,half_closed x⟩ = classOf k ⟨half y,half_closed y⟩ := by
  apply sub_eq_zero.mp; rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have H (j i) : (2 : ℤ) ∣ x j i - y j i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    (by rw [Int.cast_sub]; exact sub_eq_zero.mpr (congrFun (congrFun h j) i))
  choose w hw using H; refine ⟨w,?_⟩
  funext j i; change differential (k := k) w j i = half x j i - half y j i
  have hb := hw .v .b; have hu := hw .c .u; have hp := hw .c .pt; have ha := hw .c .a
  have hc := hw .c .b; have ht := hw .c .top; have hx := hw .pt .b
  cases j <;> cases i <;> simp [differential, baseD, parity, half, halfBase] <;>
    omega

/-- **The integral Bockstein on the Moore product is half the lifted differential.**
Lift the mod-two cell values to their least nonnegative representatives, apply the integral
coboundary and divide by two. This gives an additive map from the mod-two cellular cochains
to the integral cohomology ring of the product model.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, p. 303, for the integral and mod-two Bocksteins and their
relation, and Example 3E.6, pp. 307–308, for the mod-two calculation. The integral
cochain formula for this cellular model with arbitrary mixed cup coefficient is derived here. -/
noncomputable def connecting : Co (k : ZMod 2) →+ H k where
  toFun x := classOf k ⟨half (lift₂ k x),half_closed _⟩
  map_zero' := by
    have e : lift₂ k 0 = 0 := by funext j i; rfl
    rw [e, ← (classOf k).map_zero]; congr 1
    apply Subtype.ext; funext j i; cases j <;> cases i <;> simp [half,halfBase,parity,zero_entry]
  map_add' x y := by
    have h : red k (lift₂ k (x+y)) = red k (lift₂ k x + lift₂ k y) := by
      rw [lift₂_read]; funext j i; simp [red,lift₂,add_entry]
    rw [sameLift k _ _ h, ← map_add]; congr 1
    apply Subtype.ext; funext j i; cases j <;> cases i <;> simp [half,halfBase,parity,add_entry]
    ring

/-- **Computing the connecting class with any integral lift.** For an arbitrary integral
product cochain $x$, the integral Bockstein of its reduction modulo two is represented by
half its coboundary. Thus the least nonnegative lift used to define the map can be replaced
by any integral lift without changing the result modulo integral boundaries.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, printed p. 303, for the integral connecting map and its reduction
modulo two, and Example 3E.6, printed pp. 307–308, for the mod-two Bockstein on the two products.
The integral lift formula for arbitrary mixed cup coefficient is derived here. -/
lemma connecting_lift (x : Co k) : connecting k (red k x) = classOf k ⟨half x,half_closed x⟩ :=
  sameLift k _ _ (lift₂_read k _)

lemma mod_two_d (x : Co (k : ZMod 2)) : d x = 0 := by
  rw [twice_half]; funext j i; change half x j i + half x j i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

@[expose] def elementary {R : Type*} [CommRing R] (k : R) (j : YCell) (i : XCell) : Co k :=
  Pi.single j (Pi.single i 1)

/-- **The doubled-cell connecting class is the linked degree-five generator.** In the
product of either attachment with the Moore factor, the mod-two cochain on the pair of
attached degree-two cells has integral connecting class the mixed degree-five generator.
Its integer representative takes value one on both the $(3,2)$ and $(2,3)$ cells.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the mod-two image
of the mixed class. The integral representative for arbitrary coefficient is derived here. -/
theorem connecting_mixed : connecting k (red k (elementary k .c .b)) = genT k .mix := by
  apply (additive k).injective; rw [connecting_lift, additive_class, genT_read]
  apply Prod.ext <;> funext i <;> cases i <;> simp [readCycle, free, tors, half, halfBase,
    parity, elementary]

lemma mixed_summands_not_closed : d (elementary k .v .b) ≠ 0 ∧ d (elementary k .c .u) ≠ 0 := by
  constructor <;> intro h <;> have e := congrFun (congrFun h .v) .u <;>
    simp [d,differential,baseD,parity,elementary,zero_entry] at e

end MooreCup
