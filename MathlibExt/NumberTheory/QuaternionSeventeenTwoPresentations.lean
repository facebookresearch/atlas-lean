/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.NonsplitPlaces
import Mathlib.Tactic

open scoped Quaternion
open QuaternionAlgebra Rat

namespace MetaMathlibExt
namespace SeventeenQuaternion

local instance seventeenPrime : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev prime17 : Nat.Primes := ⟨17,by decide⟩
private abbrev prime2 : Nat.Primes := ⟨2,Nat.prime_two⟩
private abbrev A := ℍ[ℚ,(-17:ℚ),(-7:ℚ)]
private abbrev B := ℍ[ℚ,(-17:ℚ),(-3:ℚ)]
private def f (v : A) : B :=
  ⟨v.re,v.imI,(2*v.imJ-17*v.imK)/3,(v.imJ+2*v.imK)/3⟩
private def g (v : B) : A :=
  ⟨v.re,v.imI,(2*v.imJ+17*v.imK)/7,(-v.imJ+2*v.imK)/7⟩
private def eqv : A ≃ₐ[ℚ] B where
  toFun := f
  invFun := g
  left_inv v := by ext <;> dsimp [f,g] <;> ring
  right_inv v := by ext <;> dsimp [f,g] <;> ring
  map_mul' x y := by ext <;> simp [f] <;> ring
  map_add' x y := by ext <;> simp [f] <;> ring
  commutes' r := by ext <;> simp [f]

private lemma valt {p : ℕ} [Fact p.Prime] (n : ℤ) (hn : ¬(p:ℤ)∣n) :
    padicValRat p n=0 ∧ residueUnitPart p n=n := by
  exact ⟨by simpa using padicValRat_pow_mul_intCast (k:=0) hn,
    by simpa using residueUnitPart_pow_mul_intCast (k:=0) hn⟩
private lemma selfVal (p : ℕ) [hp : Fact p.Prime] : padicValRat p (-(p:ℚ))=1 := by
  have h : ¬(p:ℤ)∣(-1:ℤ) := by simpa using (show ¬(p:ℤ)∣1 by exact_mod_cast hp.out.not_dvd_one)
  simp
private lemma notDvd (p q : Nat.Primes) (h : (p : ℕ) ≠ q) : ¬(p : ℤ) ∣ -(q : ℤ) := by
  rw [Int.dvd_neg]
  exact_mod_cast fun hd : (p:ℕ)∣q => h ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp hd)


private lemma two3 : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∉ quaternionRamifiedPrimes (-17) (-3) := by
  let a := Units.mk0 (-17:ℚ) (by decide); let b := Units.mk0 (-3:ℚ) (by decide)
  intro bad; have e := (mem_quaternionRamifiedPrimes_iff a b prime2).mp bad
  rw [padicHilbertSymbol_two_eq (a:=(-17:ℚ)) (b:=(-3:ℚ)) (by decide) (by decide)] at e
  have av := (valt (p:=2) (-17) (by decide)).1; have bv := (valt (p:=2) (-3) (by decide)).1
  have a8 := residueUnitPartModEight_two_pow_mul_intCast (k:=0) (c:=-17) (by decide)
  have b8 := residueUnitPartModEight_two_pow_mul_intCast (k:=0) (c:=-3) (by decide)
  simp only [Int.cast_neg,Int.cast_ofNat,pow_zero,one_mul] at av bv a8 b8
  rw [av,bv,a8,b8] at e; exact (by decide +kernel : ¬ _) e
private lemma two7 : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∉ quaternionRamifiedPrimes (-17) (-7) := by
  let a := Units.mk0 (-17:ℚ) (by decide); let b := Units.mk0 (-7:ℚ) (by decide)
  intro bad; have e := (mem_quaternionRamifiedPrimes_iff a b prime2).mp bad
  rw [padicHilbertSymbol_two_eq (a:=(-17:ℚ)) (b:=(-7:ℚ)) (by decide) (by decide)] at e
  have av := (valt (p:=2) (-17) (by decide)).1; have bv := (valt (p:=2) (-7) (by decide)).1
  have a8 := residueUnitPartModEight_two_pow_mul_intCast (k:=0) (c:=-17) (by decide)
  have b8 := residueUnitPartModEight_two_pow_mul_intCast (k:=0) (c:=-7) (by decide)
  simp only [Int.cast_neg,Int.cast_ofNat,pow_zero,one_mul] at av bv a8 b8
  rw [av,bv,a8,b8] at e; exact (by decide +kernel : ¬ _) e
private lemma classify (q : Nat.Primes) (hne : (q : ℕ) ≠ 17)
    (h₂ : prime2 ∉ quaternionRamifiedPrimes (-17) (-(q : ℚ)))
    (nonsq : ¬IsSquare (-(q : ZMod 17))) (sq : IsSquare (-17 : ZMod q)) :
    quaternionNonsplitPlaces (-17) (-(q:ℚ))={⊤,WithTop.some prime17} := by
  have neg : -(q:ℚ)<0 := by exact neg_neg_of_pos (by exact_mod_cast q.prop.pos)
  ext v; cases v using WithTop.recTopCoe with
  | top => simp [top_mem_quaternionNonsplitPlaces_iff (by decide : (-17:ℚ)≠0) neg.ne,neg]
  | coe p =>
    simp only [coe_mem_quaternionNonsplitPlaces_iff,Set.mem_insert_iff,WithTop.coe_ne_top,
      false_or,Set.mem_singleton_iff,WithTop.coe_inj]
    have neq {p q : Nat.Primes} (h : (p:ℕ)≠q) : p≠q := fun he => h (congrArg Subtype.val he)
    by_cases htwo : (p:ℕ)=2
    · obtain rfl : p=prime2 := Subtype.ext htwo
      exact iff_of_false h₂ (neq (by decide : (prime2:ℕ)≠prime17))
    rw [mem_quaternionRamifiedPrimes_iff_of_ne_two (by decide) neg.ne _ htwo]
    let primePlace : Fact (p:ℕ).Prime := ⟨p.prop⟩
    by_cases h₁₇ : (p:ℕ)=17
    · obtain rfl : p=prime17 := Subtype.ext h₁₇
      have b := valt (p:=17) (-(q:ℤ)) (notDvd prime17 q hne.symm)
      simp only [Int.cast_neg,Int.cast_natCast] at b
      exact iff_of_true (Or.inl ⟨(selfVal 17).symm ▸ (by decide : Odd (1:ℤ)),
        b.1.symm ▸ (by decide : Even (0:ℤ)),b.2.symm ▸ nonsq⟩) rfl
    by_cases hq : p=q
    · subst q; have a := valt (p:=(p:ℕ)) (-17) (notDvd p prime17 h₁₇)
      simp only [Int.cast_neg,Int.cast_ofNat] at a
      rw [a.1,a.2,selfVal]; simp [sq,neq (p:=p) (q:=prime17) h₁₇]
    have a := valt (p:=(p:ℕ)) (-17) (notDvd p prime17 h₁₇)
    have b := valt (p:=(p:ℕ)) (-(q:ℤ)) (notDvd p q (fun h => hq (Subtype.ext h)))
    simp only [Int.cast_neg,Int.cast_natCast,Int.cast_ofNat] at a b
    rw [a.1,b.1]; simp [neq (p:=p) (q:=prime17) h₁₇]

end SeventeenQuaternion

open SeventeenQuaternion in
/-- **Two quaternion bases and the ramification of the discriminant-seventeen quaternion algebra.**
In the rational quaternion algebra where i²=−17 and j²=−3, the generators i and (2+i)j/3
anticommute and have squares −17 and −7. They give an isomorphism from $(-17,-7)_{\mathbb Q}$ to
$(-17,-3)_{\mathbb Q}$. Both algebras are nonsplit precisely over the reals and over the 17-adic
rationals. They split at every other finite place, including 2, 3 and 7.

Source: John Voight, *Quaternion Algebras*, [Example 14.2.13, p. 214](https://jvoight.github.io/quat-book.pdf#page=234).
The two auxiliary primes and the generator change specialize and compare the constructions. -/
public theorem
    two_presentations_and_the_ramification_of_the_discriminant_seventeen_quaternion_algebra :
    (∃ e : ℍ[ℚ,(-17:ℚ),(-7:ℚ)] ≃ₐ[ℚ] ℍ[ℚ,(-17:ℚ),(-3:ℚ)],
      e ⟨0,1,0,0⟩=⟨0,1,0,0⟩ ∧ e ⟨0,0,1,0⟩=⟨0,0,2/3,1/3⟩) ∧
    ∀ q ∈ ({3,7} : Set ℕ), quaternionNonsplitPlaces (-17) (-(q:ℚ)) =
      {⊤,WithTop.some (⟨17,by decide⟩ : Nat.Primes)} := by
  refine ⟨⟨eqv,by ext <;> norm_num [eqv,f],by ext <;> norm_num [eqv,f]⟩,?_⟩
  intro q hq; rcases hq with h|h <;> rcases h with rfl
  · exact classify ⟨3,by decide⟩ (by decide) two3
      (by change ¬∃ x : ZMod 17, (-3:ZMod 17)=x*x; decide +kernel)
      ⟨1,by decide +kernel⟩
  · exact classify ⟨7,by decide⟩ (by decide) two7
      (by change ¬∃ x : ZMod 17, (-7:ZMod 17)=x*x; decide +kernel)
      ⟨2,by decide +kernel⟩

end MetaMathlibExt
