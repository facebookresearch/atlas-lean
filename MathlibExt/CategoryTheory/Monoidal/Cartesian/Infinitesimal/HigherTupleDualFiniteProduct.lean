/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity

/-!
# Intermediate dual augmentation over finite products

A product representation on global elements identifies the original dual-augmentation
square with the factorwise pullback criterion. The projection maps are those of the given
ring objects. To detect a bad factor, one inserts its tuple in the product with zero in
every other factor; all the word equations have positive length.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

local notation "aug[" R "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom (CommRingObjCat.X R)) :
    CommRingObjCat.mk (dualNumberObj (CommRingObjCat.X R)) ⟶ R)
local notation "ι[" A "," k "," n "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ _ ⟶ A)) (higherInfinitesimalEquations k n) :
    higherInfinitesimalsTuple A k n ⟶ ∏ᶜ fun _ : Fin n ↦ A)
local notation "power[" R "," n "]" =>
  Limits.Pi.map (fun _ : Fin n ↦ dualNumberObj.fstHom (CommRingObjCat.X R))
local notation "glob[" A "]" => (𝟙_ _ ⟶ CommRingObjCat.X A)
local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)

/-- The original intermediate-order dual augmentation square is a pullback if and only if
all of the original squares for its represented factors are pullbacks. The product ring
equivalence is supplied independently and is required to read each component by the actual
ring-object projection on global elements. -/
theorem isPullback_dualAugmentation_iff_factors (R : CommRingObjCat (Type u))
    {m : ℕ} (S : Fin m → CommRingObjCat (Type u)) (p : ∀ l, R ⟶ S l)
    (e : glob[R] ≃+* (∀ l : Fin m, glob[S l]))
    (he : ∀ (a : glob[R]) (l : Fin m), e a l = a ≫ (p l).hom)
    (k n : ℕ) (hn : 2 ≤ n) (hk : n ≤ k) :
    IsPullback (map k n (aug[R])) (ι[dualNumberObj R.X,k,n]) (ι[R.X,k,n]) (power[R,n]) ↔
      ∀ l, IsPullback (map k n (aug[S l])) (ι[dualNumberObj (S l).X,k,n])
        (ι[(S l).X,k,n]) (power[S l,n]) := by
  classical
  let read (l : Fin m) : glob[R] →+* glob[S l] :=
    ((yonedaCommRing.map (p l)).app (op (𝟙_ (Type u)))).hom
  have read_eq (l : Fin m) (a : glob[R]) : read l a = e a l := (he a l).symm
  have reflects_zero (a : glob[R]) (h : ∀ l, read l a = 0) : a = 0 := by
    apply e.injective
    funext l
    exact (read_eq l a).symm.trans ((h l).trans
      ((congrFun (map_zero e) l).symm))
  rw [isPullback_dualAugmentation_iff_word_multiplicities R k n hn hk]
  constructor
  · intro h l
    apply (isPullback_dualAugmentation_iff_word_multiplicities (S l) k n hn hk).mpr
    intro a ha w i
    let insert (j : Fin n) : ∀ r : Fin m, glob[S r] := Pi.single l (a j)
    let tuple (j : Fin n) : glob[R] := e.symm (insert j)
    have read_tuple (j : Fin n) (r : Fin m) : read r (tuple j) = insert j r := by
      have hInsert : e (tuple j) = insert j := by
        change e (e.symm (insert j)) = insert j
        exact e.apply_symm_apply (insert j)
      exact (read_eq r (tuple j)).trans (congrFun hInsert r)
    have hWords (v : Fin (k + 1) → Fin n) : (∏ j, tuple (v j)) = 0 := by
      apply reflects_zero
      intro r
      simp only [map_prod, read_tuple, insert]
      by_cases hrl : r = l
      · subst r
        simpa only [Pi.single_eq_same] using ha v
      · simp only [Pi.single_eq_of_ne hrl, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, zero_pow (Nat.succ_ne_zero k)]
    have hRead := congrArg (read l) (h tuple hWords w i)
    simpa only [map_mul, map_pow, map_prod, map_natCast, map_zero, read_tuple, insert,
      Pi.single_eq_same] using hRead
  · intro h a ha w i
    apply reflects_zero
    intro l
    let aFactor (j : Fin n) : glob[S l] := read l (a j)
    have hFactor (v : Fin (k + 1) → Fin n) : (∏ j, aFactor (v j)) = 0 := by
      simpa only [aFactor, map_prod, map_zero] using congrArg (read l) (ha v)
    have hvanish := (isPullback_dualAugmentation_iff_word_multiplicities (S l) k n hn hk).mp
      (h l) aFactor hFactor w i
    simpa only [aFactor, map_mul, map_pow, map_prod, map_natCast] using hvanish

end CategoryTheory.higherInfinitesimalsTuple
