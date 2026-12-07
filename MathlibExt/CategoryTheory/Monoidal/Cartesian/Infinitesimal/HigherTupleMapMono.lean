/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Monicity of higher infinitesimal tuple maps

At positive order and arity, a ring map is cancellable on higher tuples exactly when
no nonzero nilpotent generalized element belongs to its kernel. A square-zero element
in the kernel can be tested in one coordinate, while differences of corresponding
coordinates of two higher tuples are nilpotent in the stage ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {k n : ℕ} {R S : CommRingObjCat C}
  [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

/-- At positive order and arity, the original map of higher infinitesimal tuples is monic
if and only if every nilpotent in the kernel of each stage's Yoneda ring map is zero.
Postcomposition by `f.hom` is the underlying function of that stage map. -/
theorem mono_map_iff_no_nilpotent_kernel (hk : 0 < k) (hn : 0 < n) (f : R ⟶ S) :
    Mono (map k n f) ↔
      ∀ (T : C) (a : T ⟶ R.X), a ≫ f.hom = 0 → IsNilpotent a → a = 0 := by
  constructor
  · intro hf T a ha hnil
    let _ : Mono (map k n f) := hf
    let φ : (T ⟶ R.X) →+* (T ⟶ S.X) := ((yonedaCommRing.map f).app (op T)).hom
    change φ a = 0 at ha
    have square_zero (x : T ⟶ R.X) (hx : φ x = 0) (hsq : x ^ 2 = 0) : x = 0 := by
      classical
      let label : Fin n := ⟨0, hn⟩
      let entries (i : Fin n) : T ⟶ R.X := if i = label then x else 0
      have words (w : Fin (k + 1) → Fin n) : (∏ j, entries (w j)) = 0 := by
        by_cases h : ∀ j, w j = label
        · simp only [entries, h, ite_eq_left rfl, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          exact pow_eq_zero_of_le (by omega) hsq
        · obtain ⟨j, hj⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      have zero_words (_w : Fin (k + 1) → Fin n) :
          (∏ _j : Fin (k + 1), (0 : T ⟶ R.X)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl
      let p := lift R.X k n entries words
      let z := lift R.X k n (fun _ ↦ (0 : T ⟶ R.X)) zero_words
      have hread (g : Fin n → (T ⟶ R.X))
          (hg : ∀ w : Fin (k + 1) → Fin n, (∏ j, g (w j)) = 0) (i : Fin n) :
          (lift R.X k n g hg ≫ map k n f) ≫ coord S.X k n i = φ (g i) := by
        rw [Category.assoc, map_coord, ← Category.assoc, lift_coord]
        rfl
      have himage : p ≫ map k n f = z ≫ map k n f := by
        apply hom_ext S.X k n
        intro i
        refine (hread entries words i).trans ?_
        refine Eq.trans ?_ (hread (fun _ ↦ 0) zero_words i).symm
        by_cases hi : i = label
        · simp only [entries, ite_eq_left hi, hx, map_zero]
        · simp only [entries, ite_eq_right hi]
      have hpz : p = z := (cancel_mono (map k n f)).mp himage
      have hcoord := congrArg (fun t : T ⟶ higherInfinitesimalsTuple R.X k n ↦
        t ≫ coord R.X k n label) hpz
      change lift R.X k n entries words ≫ coord R.X k n label =
        lift R.X k n (fun _ ↦ (0 : T ⟶ R.X)) zero_words ≫ coord R.X k n label at hcoord
      have hentry : entries label = x := ite_eq_left rfl
      rw [lift_coord, lift_coord] at hcoord
      exact hentry.symm.trans hcoord
    have descend (r : ℕ) (hr : a ^ (r + 1) = 0) : a = 0 := by
      induction r with
      | zero => simpa only [Nat.zero_add, pow_one] using hr
      | succ r ih =>
        refine ih (square_zero (a ^ (r + 1)) ?_ ?_)
        · rw [map_pow, ha, zero_pow (Nat.succ_ne_zero r)]
        · rw [← pow_mul]
          exact pow_eq_zero_of_le (by omega) hr
    obtain ⟨m, hm⟩ := hnil
    exact descend m (pow_eq_zero_of_le (Nat.le_succ m) hm)
  · intro h
    refine ⟨fun {T} x y hxy ↦ ?_⟩
    apply hom_ext R.X k n
    intro i
    let a := x ≫ coord R.X k n i
    let b := y ≫ coord R.X k n i
    let φ : (T ⟶ R.X) →+* (T ⟶ S.X) := ((yonedaCommRing.map f).app (op T)).hom
    have ha : IsNilpotent a := ⟨k + 1, coord_pow R.X k n x i⟩
    have hb : IsNilpotent b := ⟨k + 1, coord_pow R.X k n y i⟩
    have he : φ a = φ b := by
      change a ≫ f.hom = b ≫ f.hom
      simpa only [a, b, Category.assoc, map_coord] using
        congrArg (fun t : T ⟶ higherInfinitesimalsTuple S.X k n ↦ t ≫ coord S.X k n i) hxy
    have hz : (a - b) ≫ f.hom = 0 := by
      change φ (a - b) = 0
      rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (h T (a - b) hz ((Commute.all a b).isNilpotent_sub ha hb))

end CategoryTheory.higherInfinitesimalsTuple
