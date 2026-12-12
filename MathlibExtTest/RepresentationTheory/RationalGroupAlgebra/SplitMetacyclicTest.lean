/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.RationalGroupAlgebra.SplitMetacyclic

/-!
# Concrete split metacyclic rational group algebras
-/

namespace MonoidAlgebra

private def fourUnit : (ZMod 9)ˣ := ⟨4, 7, by decide, by decide⟩

private def integerPowers {q : ℕ} (u : (ZMod q)ˣ) : ℤ →+ Additive (ZMod q)ˣ where
  toFun z := Additive.ofMul (u ^ z)
  map_zero' := congrArg Additive.ofMul (zpow_zero u)
  map_add' x y := congrArg Additive.ofMul (zpow_add u x y)

private def residuePowers {q d : ℕ} (u : (ZMod q)ˣ) (hu : u ^ d = 1) :
    ZMod d →+ Additive (ZMod q)ˣ :=
  ZMod.lift d ⟨integerPowers u, by
    apply Additive.toMul.injective
    change u ^ (d : ℤ) = 1
    rwa [zpow_natCast]⟩

private def unitAction {q d : ℕ} (u : (ZMod q)ˣ) (hu : u ^ d = 1) :
    Multiplicative (ZMod d) →* MulAut (Multiplicative (ZMod q)) := by
  let liftAut : Multiplicative (AddAut (ZMod q)) →*
      MulAut (Multiplicative (ZMod q)) :=
    { toFun := fun f ↦ AddEquiv.toMultiplicative f.toAdd
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact liftAut.comp (AddAut.mulLeft.comp (residuePowers u hu).toMultiplicativeLeft)

private lemma unitAction_generator {q d : ℕ} (u : (ZMod q)ˣ) (hu : u ^ d = 1) :
    unitAction u hu (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (u : ZMod q) := by
  apply Multiplicative.toAdd.injective
  change ((residuePowers u hu 1).toMul : ZMod q) * 1 = u
  rw [residuePowers, ← Int.cast_one, ZMod.lift_coe]
  change ((u ^ (1 : ℤ) : (ZMod q)ˣ) : ZMod q) * 1 = u
  rw [zpow_one, mul_one]

private lemma fourUnit_pow_eq_one (d : ℕ) (hd : 3 ∣ d) : fourUnit ^ d = 1 := by
  obtain ⟨j, rfl⟩ := hd
  rw [pow_mul, show fourUnit ^ 3 = 1 by
    apply Units.ext
    decide, one_pow]

private abbrev residueAction (d : ℕ) (hd : 3 ∣ d) := unitAction fourUnit (fourUnit_pow_eq_one d hd)

private lemma residueAction_generator (d : ℕ) (hd : 3 ∣ d) :
    residueAction d hd (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (4 : ZMod 9) :=
  unitAction_generator fourUnit (fourUnit_pow_eq_one d hd)

private lemma orderOf_four : orderOf (4 : ZMod 9) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

private abbrev group27 :=
  SemidirectProduct (Multiplicative (ZMod 9)) (Multiplicative (ZMod 3))
    (residueAction 3 dvd_rfl)

-- Case (1), at equality m = n - s. The case has four field factors and one 3 × 3 block.
private theorem group27_decomposition :
    Nonempty (MonoidAlgebra ℚ group27 ≃ₐ[ℚ]
      (ℚ ×
        ((i : Set.Icc 1 (1 : ℕ)) → Fin (3 ^ i.1 + 3 ^ (i.1 - 1)) → CyclotomicField (3 ^ i.1) ℚ) ×
        ((i : Set.Icc 2 (1 : ℕ)) → Fin 3 → CyclotomicField (3 ^ i.1) ℚ) ×
        ((t : Set.Icc 1 (1 : ℕ)) → Fin (3 ^ (1 - t.1)) →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)))) := by
  have h := exists_algEquiv_splitMetacyclic 3 2 1 1 4 (by decide) ⟨1, rfl⟩
    (by decide) (by decide) (by decide) orderOf_four (residueAction 3 dvd_rfl)
    (residueAction_generator 3 dvd_rfl) group27 (MulEquiv.refl _)
  exact h.1 (by decide)

private abbrev group81 :=
  SemidirectProduct (Multiplicative (ZMod 9)) (Multiplicative (ZMod 9))
    (residueAction 9 (by decide))

-- Case (2a), at equality k = s. Both factors indexed from 1 through k - 1 are empty.
private theorem group81_decomposition :
    Nonempty (MonoidAlgebra ℚ group81 ≃ₐ[ℚ]
      (ℚ ×
        ((i : Set.Icc 1 (1 : ℕ)) →
          Fin (3 ^ i.1 + 3 ^ (i.1 - 1)) → CyclotomicField (3 ^ i.1) ℚ) ×
        ((i : Set.Icc 2 (2 : ℕ)) → Fin 3 → CyclotomicField (3 ^ i.1) ℚ) ×
        ((t : Set.Icc 1 (0 : ℕ)) → Fin 3 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)) ×
        ((t : Set.Icc 1 (0 : ℕ)) → (i : Set.Icc 2 (2 - t.1)) → Fin 2 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField (3 ^ i.1) ℚ)) ×
        ((t : Set.Icc 1 (1 : ℕ)) → Fin (3 ^ (2 - t.1)) →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)))) := by
  let hd : 3 ∣ 9 := by decide
  have h := exists_algEquiv_splitMetacyclic 3 2 2 1 4 (by decide) ⟨1, rfl⟩
    (by decide) (by decide) (by decide) orderOf_four (residueAction 9 hd)
    (residueAction_generator 9 hd) group81 (MulEquiv.refl _)
  exact (h.2 1 (by decide) rfl).1 (by decide)

private abbrev group243 :=
  SemidirectProduct (Multiplicative (ZMod 9)) (Multiplicative (ZMod 27))
    (residueAction 27 (by decide))

-- Case (2b), with two 3 × 3 blocks over the ninth cyclotomic field in the last factor.
private theorem group243_decomposition :
    Nonempty (MonoidAlgebra ℚ group243 ≃ₐ[ℚ]
      (ℚ ×
        ((i : Set.Icc 1 (1 : ℕ)) →
          Fin (3 ^ i.1 + 3 ^ (i.1 - 1)) → CyclotomicField (3 ^ i.1) ℚ) ×
        ((i : Set.Icc 2 (3 : ℕ)) → Fin 3 → CyclotomicField (3 ^ i.1) ℚ) ×
        ((t : Set.Icc 1 (1 : ℕ)) → Fin 3 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)) ×
        ((t : Set.Icc 1 (1 : ℕ)) → (i : Set.Icc 2 (3 - t.1)) → Fin 2 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField (3 ^ i.1) ℚ)))) := by
  let hd : 3 ∣ 27 := by decide
  have h := exists_algEquiv_splitMetacyclic 3 2 3 1 4 (by decide) ⟨1, rfl⟩
    (by decide) (by decide) (by decide) orderOf_four (residueAction 27 hd)
    (residueAction_generator 27 hd) group243 (MulEquiv.refl _)
  exact (h.2 2 (by decide) rfl).2 (by decide)

private def fourUnit27 : (ZMod 27)ˣ := ⟨4, 7, by decide, by decide⟩

private lemma fourUnit27_pow : fourUnit27 ^ 27 = 1 := by
  apply Units.ext
  decide

private lemma orderOf_four_mod27 : orderOf (4 : ZMod 27) = 3 ^ 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p := 3) (n := 1) (by decide) (by decide)

private abbrev group729 :=
  SemidirectProduct (Multiplicative (ZMod 27)) (Multiplicative (ZMod 27))
    (unitAction fourUnit27 fourUnit27_pow)

-- Case (2a) with k = s = 2. Both matrix ranges 1 through k - 1 and k through s are nonempty.
private theorem group729_decomposition :
    Nonempty (MonoidAlgebra ℚ group729 ≃ₐ[ℚ]
      (ℚ ×
        ((i : Set.Icc 1 (1 : ℕ)) →
          Fin (3 ^ i.1 + 3 ^ (i.1 - 1)) → CyclotomicField (3 ^ i.1) ℚ) ×
        ((i : Set.Icc 2 (3 : ℕ)) → Fin 3 → CyclotomicField (3 ^ i.1) ℚ) ×
        ((t : Set.Icc 1 (1 : ℕ)) → Fin 3 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)) ×
        ((t : Set.Icc 1 (1 : ℕ)) → (i : Set.Icc 2 (3 - t.1)) → Fin 2 →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField (3 ^ i.1) ℚ)) ×
        ((t : Set.Icc 2 (2 : ℕ)) → Fin (3 ^ (3 - t.1)) →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 3 ℚ)))) := by
  have h := exists_algEquiv_splitMetacyclic 3 3 3 2 4 (by decide) ⟨1, rfl⟩
    (by decide) (by decide) (by decide) orderOf_four_mod27 (unitAction fourUnit27 fourUnit27_pow)
    (unitAction_generator fourUnit27 fourUnit27_pow) group729 (MulEquiv.refl _)
  exact (h.2 2 (by decide) rfl).1 (by decide)

private abbrev trivialAction :
    Multiplicative (ZMod 1) →* MulAut (Multiplicative (ZMod 9)) := 1

private abbrev trivialActingGroup :=
  SemidirectProduct (Multiplicative (ZMod 9)) (Multiplicative (ZMod 1)) trivialAction

-- The boundary m = s = 0 exercises the trivial action and the empty matrix product.
private theorem trivialAction_decomposition :
    Nonempty (MonoidAlgebra ℚ trivialActingGroup ≃ₐ[ℚ]
      (ℚ ×
        ((i : Set.Icc 1 (0 : ℕ)) →
          Fin (3 ^ i.1 + 3 ^ (i.1 - 1)) → CyclotomicField (3 ^ i.1) ℚ) ×
        ((i : Set.Icc 1 (2 : ℕ)) → Fin 1 → CyclotomicField (3 ^ i.1) ℚ) ×
        ((t : Set.Icc 1 (0 : ℕ)) → Fin (3 ^ (0 - t.1)) →
          Matrix (Fin (3 ^ t.1)) (Fin (3 ^ t.1)) (CyclotomicField 9 ℚ)))) := by
  have h := exists_algEquiv_splitMetacyclic 3 2 0 0 1 (by decide) ⟨1, rfl⟩
    (by decide) (by decide) (by decide) (by simp) trivialAction rfl
    trivialActingGroup (MulEquiv.refl _)
  exact h.1 (by decide)

end MonoidAlgebra
