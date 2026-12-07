/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualAugmentationIdeal

/-!
# The high-arity dual augmentation over prime-power residue rings

Pulling an ideal back to the integers gives a principal ideal whose generator
can be chosen as a power of the prime. The native dual-augmentation criterion
compares the two consecutive powers of such an ideal.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

local notation "A[" p "," e "]" => ZMod (p ^ e)

private theorem primePowerIdeal {H : Type u} [CommRing H] {p e : ℕ}
    (hp : p.Prime) (eval : H ≃+* A[p,e]) (I : Ideal H) :
    ∃ t ≤ e, I = Ideal.span {(p : H) ^ t} := by
  let f : ℤ →+* H := eval.symm.toRingHom.comp (Int.castRingHom A[p,e])
  have hf : Function.Surjective f := eval.symm.surjective.comp ZMod.intCast_surjective
  let J := I.comap f
  let z : ℤ := Submodule.IsPrincipal.generator J
  have gen : Ideal.span {z} = J := Ideal.span_singleton_generator J
  have modulus_mem : ((p ^ e : ℕ) : ℤ) ∈ J := by
    change eval.symm ((↑(((p ^ e : ℕ) : ℤ))) : A[p,e]) ∈ I
    rw [Int.cast_natCast, ZMod.natCast_self, map_zero]
    exact I.zero_mem
  have divides : z ∣ ((p ^ e : ℕ) : ℤ) :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).1 modulus_mem
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at divides
  obtain ⟨t, ht, hpow⟩ := (Nat.dvd_prime_pow hp).1 divides
  refine ⟨t, ht, ?_⟩
  have Jnat : Ideal.span ({(z.natAbs : ℤ)} : Set ℤ) = J := (Int.span_natAbs z).trans gen
  calc
    I = Ideal.map f J := (Ideal.map_comap_of_surjective f hf I).symm
    _ = Ideal.map f (Ideal.span {((p ^ t : ℕ) : ℤ)}) := by rw [← hpow, Jnat]
    _ = Ideal.span {(p : H) ^ t} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Nat.cast_pow]

private theorem principalPowerZero {H : Type u} [CommRing H] {p e : ℕ}
    (hp : p.Prime) (eval : H ≃+* A[p,e]) (t s : ℕ) :
    Ideal.span ({(p : H) ^ t} : Set H) ^ s = ⊥ ↔ e ≤ s * t := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← pow_mul, Nat.mul_comm t s]
  calc
    _ ↔ eval ((p : H) ^ (s * t)) = eval 0 := eval.injective.eq_iff.symm
    _ ↔ e ≤ s * t := by
      rw [map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
        Nat.pow_dvd_pow_iff_le_right hp.one_lt]

private theorem generatedIdealThreshold {H : Type u} [CommRing H] {p e k : ℕ}
    (hp : p.Prime) (eval : H ≃+* A[p,e]) (hk : 0 < k) :
    (∀ a : Fin k → H, Ideal.span (Set.range a) ^ (k + 1) = ⊥ →
      Ideal.span (Set.range a) ^ k = ⊥) ↔ e ≤ k * (e ⌈/⌉ (k + 1)) := by
  let d := e ⌈/⌉ (k + 1)
  constructor
  · intro h
    let g : H := (p : H) ^ d
    have hr : Set.range (fun _ : Fin k ↦ g) = {g} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact Set.mem_singleton g
      · intro hx
        exact ⟨⟨0, hk⟩, (Set.mem_singleton_iff.mp hx).symm⟩
    have hz : Ideal.span (Set.range (fun _ : Fin k ↦ g)) ^ (k + 1) = ⊥ := by
      rw [hr]
      exact (principalPowerZero hp eval d (k + 1)).2
        ((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 (le_refl d))
    have hkzero := h (fun _ ↦ g) hz
    rw [hr] at hkzero
    exact (principalPowerZero hp eval d k).1 hkzero
  · intro h a ha
    obtain ⟨t, _, ht⟩ := primePowerIdeal hp eval (Ideal.span (Set.range a))
    rw [ht] at ha ⊢
    have hdt : d ≤ t := (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2
      ((principalPowerZero hp eval t (k + 1)).1 ha)
    exact (principalPowerZero hp eval t k).2 (h.trans (Nat.mul_le_mul_left k hdt))

variable {p e : ℕ} [CommRingObj (C := Type) A[p,e]]

local notation "D" => dualNumberObj A[p,e]
local notation "aug" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom A[p,e]) :
    CommRingObjCat.mk D ⟶ CommRingObjCat.mk A[p,e])
local notation "inc[" X "," k "," n "]" =>
  (polynomialLocus.ι X (Int.castRingHom (𝟙_ _ ⟶ X)) (higherInfinitesimalEquations k n) :
    higherInfinitesimalsTuple X k n ⟶ ∏ᶜ fun _ : Fin n ↦ X)

/-- Over `ZMod (p^e)` with its ordinary ring operations on global elements, the native
order-`k` dual-augmentation square with at least `k+1` labels is a pullback exactly when
`e ≤ k * ⌈e/(k+1)⌉`. The additional labels beyond `k+1` do not change the criterion. -/
theorem isPullback_dualAugmentation_highArity_primePower_iff
    (hp : p.Prime) (_he : 0 < e) (k extra : ℕ) (hk : 2 ≤ k)
    (eval : (𝟙_ Type ⟶ A[p,e]) ≃+* A[p,e]) :
    IsPullback (map k (k + (extra + 1)) aug)
      (inc[D,k,k + (extra + 1)]) (inc[A[p,e],k,k + (extra + 1)])
      (Limits.Pi.map (f := fun _ : Fin (k + (extra + 1)) ↦ D)
        (g := fun _ : Fin (k + (extra + 1)) ↦ A[p,e]) (fun _ ↦ dualNumberObj.fstHom A[p,e])) ↔
      e ≤ k * (e ⌈/⌉ (k + 1)) := by
  rw [isPullback_dualAugmentation_iff_ideal_powers _ k extra hk]
  exact generatedIdealThreshold hp eval (by omega)

end CategoryTheory.higherInfinitesimalsTuple
