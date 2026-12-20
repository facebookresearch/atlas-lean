/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Two products of order 1260 at the least prime modulus -/

namespace MetaMathlibExt
private lemma products {M : Type*} [CommMonoid M] (a b : M) (h : orderOf a = 60)
    (j : orderOf b = 630) : orderOf (a^3)=20 ∧ orderOf (b^10)=63 ∧ orderOf (a^15)=4 ∧
    orderOf (b^2)=315 ∧ orderOf (a^3*b^10)=1260 ∧ orderOf (a^15*b^2)=1260 := by
  have P (i : ℕ) (hi : i≠0) := orderOf_pow' a hi
  have Q (i : ℕ) (hi : i≠0) := orderOf_pow' b hi
  simp only [h] at P; simp only [j] at Q
  have A : orderOf (a^3)=20 := (P 3 (by decide)).trans (by decide)
  have B : orderOf (b^10)=63 := (Q 10 (by decide)).trans (by decide)
  have C : orderOf (a^15)=4 := (P 15 (by decide)).trans (by decide)
  have D : orderOf (b^2)=315 := (Q 2 (by decide)).trans (by decide)
  refine ⟨A,B,C,D,?_,?_⟩
  · rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [A,B]; decide),A,B]
  · rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [C,D]; decide),C,D]
private lemma primitive : orderOf (17:ZMod 2521)=2520 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
  intro p hp h; have W := Nat.mem_primeFactors.mpr ⟨hp,h,(by decide : 2520≠0)⟩
  rw [show Nat.primeFactors 2520={2,3,5,7} by decide +kernel] at W
  simp only [Finset.mem_insert,Finset.mem_singleton] at W
  rcases W with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma marked : orderOf (2198:ZMod 2521)=60 ∧ orderOf (328:ZMod 2521)=630 := by
  constructor
  · rw [show (2198:ZMod 2521)=17^42 by decide +kernel,orderOf_pow' _ (by decide),primitive]; decide
  · rw [show (328:ZMod 2521)=17^4 by decide +kernel,orderOf_pow' _ (by decide),primitive]; decide

/-- **Two different products have order 1260 at the least possible prime modulus.**
If $a,b$ are units of orders $60$ and $630$ modulo some $n$, then $a^3b^{10}$ and $a^{15}b^2$ both
have order $1260$, since $a^3,b^{10}$ have orders $20,63$ and $a^{15},b^2$ have orders $4,315$. The
least prime modulus admitting such $a,b$ is $2521$. Modulo $2521$, the unit $17$ has order $2520$.
There $a=17^{42}=2198$ and $b=17^4=328$ have orders $60$ and $630$, and give $a^3b^{10}=1550$ and
$a^{15}b^2=166$, both of order $1260$, with $1550^{353}=166$.

Source: K. Conrad, [*Orders of units in modular arithmetic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf),
Example 5.8, p. 11. The least prime modulus, the order of $17$ and the explicit residues are
derived here. -/
public theorem two_marked_products_of_order_1260_at_the_least_possible_prime :
    (∀ (n : ℕ) (a b : (ZMod n)ˣ), orderOf a=60 → orderOf b=630 →
      orderOf (a^3)=20 ∧ orderOf (b^10)=63 ∧ orderOf (a^15)=4 ∧ orderOf (b^2)=315 ∧
      orderOf (a^3*b^10)=1260 ∧ orderOf (a^15*b^2)=1260) ∧
    IsLeast {p : ℕ | p.Prime ∧ ∃ a b : (ZMod p)ˣ, orderOf a=60 ∧ orderOf b=630} 2521 ∧
    orderOf (17:ZMod 2521)=2520 ∧ (17:ZMod 2521)^42=2198 ∧ (17:ZMod 2521)^4=328 ∧
    orderOf (2198:ZMod 2521)=60 ∧ orderOf (328:ZMod 2521)=630 ∧
    (2198:ZMod 2521)^3*328^10=1550 ∧ (2198:ZMod 2521)^15*328^2=166 ∧
    orderOf (1550:ZMod 2521)=1260 ∧ orderOf (166:ZMod 2521)=1260 ∧ (1550:ZMod 2521)^353=166 := by
  obtain ⟨A,B⟩ := marked; obtain ⟨_,_,_,_,U,V⟩ := products _ _ A B
  have u : (2198:ZMod 2521)^3*328^10=1550 := by decide +kernel
  have v : (2198:ZMod 2521)^15*328^2=166 := by decide +kernel
  rw [u] at U; rw [v] at V
  refine ⟨fun _ a b ↦ products a b,⟨?_,?_⟩,primitive,by decide +kernel,by decide +kernel,
    A,B,u,v,U,V,by decide +kernel⟩
  · exact ⟨by norm_num,ZMod.unitOfCoprime 2198 (by decide),ZMod.unitOfCoprime 328 (by decide),
      (orderOf_units (y:=ZMod.unitOfCoprime 2198 (by decide : Nat.Coprime 2198 2521))).symm.trans A,
      (orderOf_units (y:=ZMod.unitOfCoprime 328 (by decide : Nat.Coprime 328 2521))).symm.trans B⟩
  · rintro p ⟨hp,a,b,A,B⟩; let _ : Fact p.Prime := ⟨hp⟩
    have x := ZMod.orderOf_units_dvd_card_sub_one a; have y := ZMod.orderOf_units_dvd_card_sub_one b
    rw [A] at x; rw [B] at y; have l := Nat.lcm_dvd x y
    rw [show Nat.lcm 60 630=1260 by decide] at l
    have not : p≠1261 := fun h ↦
      (show ¬ Nat.Prime 1261 from Nat.not_prime_mul (a:=13) (b:=97) (by decide) (by decide))
        (h ▸ hp)
    have pos := hp.two_le; omega

end MetaMathlibExt
