/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The group discriminant in quadratic reciprocity

For the power action of the units on a finite abelian group, inversion has singletons and
pairs as its orbits. The sizes of the two parts determine the signed integer in the
Duke–Hopkins reciprocity law.
-/

namespace MathlibExt.NumberTheory

/-- **The Duke–Hopkins group discriminant is zero or one modulo four.**
Let $G$ be a finite commutative group of order $n$, and let $r$ be the number of elements equal to
their own inverse. Then $(-1)^{(n-r)/2}n^r$ is congruent to $0$ modulo $4$ if $n$ is even and to $1$
if $n$ is odd. We only assert the congruence, not the reciprocity law.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 5, §3,
Lemma 5.5 and its proof, pp. 74–75,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>. -/
public theorem duke_hopkins_group_discriminant_mod_four (G : Type*) [CommGroup G] [Finite G] :
    let n := Nat.card G
    let r := Nat.card {x : G // x⁻¹ = x}
    ((-1 : ℤ) ^ ((n-r)/2) * (n : ℤ)^r) % 4 = if Even n then 0 else 1 := by
  classical
  let := Fintype.ofFinite G
  intro n r
  let T := {x : G // x⁻¹ = x}
  have pos : 0 < r := by
    let : Nonempty T := ⟨⟨1, inv_one⟩⟩
    exact Nat.card_pos (α := T)
  have parity : n % 2 = r % 2 := by
    let h := Equiv.Perm.card_fixedPoints_modEq (f := fun x : G ↦ x⁻¹) (p := 2) (n := 1)
      (by ext x; simp [Function.iterate_succ_apply'])
    change Nat.card G % 2 = Nat.card (Function.fixedPoints (fun x : G ↦ x⁻¹)) % 2
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact h
  split_ifs with he
  · obtain ⟨a, ha⟩ := he
    have t : r = (r-2)+2 := by omega
    rw [t, pow_add, ha]; push_cast
    apply Int.emod_eq_zero_of_dvd; exact ⟨(-1 : ℤ)^_ * (↑a+↑a)^(r-2) * a^2, by ring⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp he
    have eq (x : T) : (x : G) = 1 := by
      have sq : (x : G)^2 = 1 := by
        rw [sq, ← inv_mul_cancel (x : G)]; exact congrArg (· * (x:G)) x.property.symm
      have dvd := orderOf_dvd_of_pow_eq_one sq
      have d : orderOf (x : G) ∣ Fintype.card G := orderOf_dvd_card
      have k : orderOf (x : G) = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h|h
        · exact h
        · rw [h, ← Nat.card_eq_fintype_card] at d; exact (he (even_iff_two_dvd.mpr d)).elim
      exact orderOf_eq_one_iff.mp k
    have one : r = 1 := by
      let : Unique T := ⟨⟨⟨1, inv_one⟩⟩, fun x ↦ Subtype.ext (eq x)⟩
      exact Nat.card_unique
    rw [one, pow_one]
    rcases hodd with ⟨k,hk⟩; rw [hk]; push_cast
    have z : 2*k/2=k := by omega
    rw [z]; rcases Nat.even_or_odd k with h|h
    · rw [h.neg_one_pow]; obtain ⟨a,ha⟩ := h; omega
    · rw [h.neg_one_pow]; obtain ⟨a,ha⟩ := h; omega

end MathlibExt.NumberTheory
