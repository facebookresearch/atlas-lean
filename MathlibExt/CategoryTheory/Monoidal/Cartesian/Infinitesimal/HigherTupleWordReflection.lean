/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-! The native square of tuple loci inside coordinate powers is cartesian precisely when
all the defining words are jointly reflected at every generalized stage. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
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
  (k n : ℕ) {R S : CommRingObjCat C}
  [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

local notation "ι[" A "]" =>
  (polynomialLocus.ι (CommRingObjCat.X A) (Int.castRingHom (𝟙_ C ⟶ CommRingObjCat.X A))
    (higherInfinitesimalEquations k n) :
      higherInfinitesimalsTuple (CommRingObjCat.X A) k n ⟶
        ∏ᶜ fun _ : Fin n ↦ CommRingObjCat.X A)

local notation "power[" f "]" => Limits.Pi.map (fun _ : Fin n ↦ CommRingObjCat.Hom.hom f)

private theorem map_inclusion_comm (f : R ⟶ S) :
    map k n f ≫ ι[S] = ι[R] ≫ power[f] := by
  apply Pi.hom_ext
  intro i
  have e : map k n f ≫ (ι[S] ≫ Pi.π _ i) = (ι[R] ≫ Pi.π _ i) ≫ f.hom :=
    map_coord k n f i
  exact (Category.assoc _ _ _).trans (e.trans ((Category.assoc _ _ _).trans
    ((congrArg (ι[R] ≫ ·) (Limits.Pi.map_π (fun _ : Fin n ↦ f.hom) i).symm).trans
      (Category.assoc _ _ _).symm)))

/-- The square of the original higher tuple inclusions and coordinatewise ring maps is a
pullback exactly when joint vanishing of all target words implies joint vanishing of all
source words at every stage. The words have length `k + 1` and may repeat labels. -/
theorem isPullback_map_iff_reflects_words (f : R ⟶ S) :
    IsPullback (map k n f) (ι[R]) (ι[S]) (power[f]) ↔
      ∀ (T : C) (x : Fin n → (T ⟶ R.X)),
        (∀ w : Fin (k + 1) → Fin n, (∏ j, x (w j) ≫ f.hom) = 0) →
        ∀ w : Fin (k + 1) → Fin n, (∏ j, x (w j)) = 0 := by
  constructor
  · intro h T x hx w
    let q := lift S.X k n (fun i ↦ x i ≫ f.hom) hx
    have compat : q ≫ ι[S] = Pi.lift x ≫ power[f] := by
      apply Pi.hom_ext
      intro i
      have e : q ≫ (ι[S] ≫ Pi.π _ i) = x i ≫ f.hom :=
        lift_coord S.X k n (fun j ↦ x j ≫ f.hom) hx i
      have v : (Pi.lift x ≫ power[f]) ≫ Pi.π _ i = x i ≫ f.hom := by
        rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
      exact (Category.assoc _ _ _).trans (e.trans v.symm)
    have coord_eq (i : Fin n) : h.lift q (Pi.lift x) compat ≫ coord R.X k n i = x i :=
      (Category.assoc (h.lift q (Pi.lift x) compat) (ι[R]) (Pi.π _ i)).symm.trans
        ((congrArg (fun g ↦ g ≫ Pi.π _ i) (h.lift_snd q (Pi.lift x) compat)).trans
          (Pi.lift_comp_π x i))
    simpa only [coord_eq] using prod_coord R.X k n (h.lift q (Pi.lift x) compat) w
  · intro h
    let comm := map_inclusion_comm k n f
    refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
    let x (i : Fin n) := s.snd ≫ Pi.π _ i
    have hx (i : Fin n) : x i ≫ f.hom = s.fst ≫ coord S.X k n i := by
      have e := congrArg (fun g ↦ g ≫ Pi.π (fun _ : Fin n ↦ S.X) i) s.condition.symm
      have v : (s.snd ≫ power[f]) ≫ Pi.π _ i = x i ≫ f.hom := by
        rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
      exact v.symm.trans (e.trans (Category.assoc s.fst (ι[S]) (Pi.π _ i)))
    have words (w : Fin (k + 1) → Fin n) : (∏ j, x (w j)) = 0 :=
      h s.pt x (fun w ↦ by simp only [hx]; exact prod_coord S.X k n s.fst w) w
    let p := lift R.X k n x words
    have hp (i : Fin n) : p ≫ coord R.X k n i = x i := lift_coord R.X k n _ words i
    refine ⟨p, ?_, ?_, ?_⟩
    · change p ≫ map k n f = s.fst
      apply hom_ext S.X k n
      intro i
      rw [Category.assoc, map_coord, ← Category.assoc, hp, hx]
    · change p ≫ ι[R] = s.snd
      apply Pi.hom_ext
      intro i
      exact (Category.assoc p (ι[R]) (Pi.π _ i)).trans (hp i)
    · intro m _ hm
      change m ≫ ι[R] = s.snd at hm
      apply hom_ext R.X k n
      intro i
      rw [hp]
      exact (Category.assoc m (ι[R]) (Pi.π _ i)).symm.trans
        (congrArg (fun g ↦ g ≫ Pi.π _ i) hm)

end CategoryTheory.higherInfinitesimalsTuple
