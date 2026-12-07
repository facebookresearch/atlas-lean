/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualHighArityPrimePower
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordReflection
import Mathlib.Data.ZMod.Basic
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
At order three and arity four, the four-label word `0123` has a nonzero epsilon
coefficient modulo `16`. Modulo `32`, the four distinct nonzero scalar coordinates
`(4,12,20,28)` have a dual lift, and a native word-reflection proof handles every stage.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualHighArityPrimePowerTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := 𝟙_ Type
private abbrev L (R : Type) [CommRingObj R] := higherInfinitesimalsTuple R 3 4
private abbrev aug (R : Type) [CommRing R] :
    CommRingObjCat.mk (dualNumberObj R) ⟶ CommRingObjCat.mk R := ⟨dualNumberObj.fstHom R⟩

local notation "inc[" R "]" =>
  (polynomialLocus.ι R (Int.castRingHom (𝟙_ Type ⟶ R)) (higherInfinitesimalEquations 3 4) :
    L R ⟶ ∏ᶜ fun _ : Fin 4 ↦ R)
local notation "power[" R "]" => Limits.Pi.map (fun _ : Fin 4 ↦ dualNumberObj.fstHom R)

private def evaluate (R : Type) [CommRing R] : (P ⟶ R) ≃+* R where
  toFun f := f PUnit.unit
  invFun r := ↾fun _ ↦ r
  left_inv _ := ConcreteCategory.hom_ext _ _ (fun ⟨⟩ ↦ rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private abbrev A := ZMod 16
private abbrev D := dualNumberObj A
private def badScalars : Fin 4 → A := ![2, 6, 10, 14]
private def badDirections : Fin 4 → A := ![0, 0, 0, 1]
private def scalar16 (i : Fin 4) : P ⟶ A := ↾fun _ ↦ badScalars i
private def bad (i : Fin 4) : P ⟶ D :=
  dualNumberObj.mk (scalar16 i) (↾fun _ ↦ badDirections i)

private theorem words16 (w : Fin 4 → Fin 4) : (∏ j, scalar16 (w j)) = 0 := by
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  exact (by decide : ∀ i j l m, badScalars i * badScalars j * badScalars l * badScalars m = 0)
    (w 0) (w 1) (w 2) (w 3)

private def target16 : P ⟶ L A := lift A 3 4 scalar16 words16

private theorem compatible16 : target16 ≫ inc[A] = Pi.lift bad ≫ power[A] := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  change target16 ≫ coord A 3 4 i = bad i ≫ dualNumberObj.fstHom A
  rw [target16, lift_coord, bad, dualNumberObj.mk_fstHom]

private theorem obstruction16 :
    ((∏ j, bad ((id : Fin 4 → Fin 4) j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 8 := by
  simp only [Fin.prod_univ_four, id_eq, bad, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

example : ¬ IsPullback (map 3 4 (aug A)) (inc[D]) (inc[A]) (power[A]) := by
  intro h
  let x := h.lift target16 (Pi.lift bad) compatible16
  have incl : x ≫ inc[D] = Pi.lift bad := h.lift_snd _ _ _
  have read (i : Fin 4) : x ≫ coord D 3 4 i = bad i :=
    (Category.assoc x (inc[D]) (Pi.π _ i)).symm.trans
      ((congrArg (fun z ↦ z ≫ Pi.π _ i) incl).trans (Pi.lift_comp_π bad i))
  have word := prod_coord D 3 4 x (id : Fin 4 → Fin 4)
  simp only [read] at word
  have hz := congrArg (fun z : P ⟶ D ↦ (z ≫ dualNumberObj.sndHom A) PUnit.unit) word
  exact (by decide : (8 : A) ≠ 0) (obstruction16.symm.trans hz)

private abbrev S := ZMod 32
private abbrev E := dualNumberObj S

private theorem quartics32 {T : Type} (a b : Fin 4 → (T ⟶ S))
    (triple : ∀ i j l, a i * a j * a l = 0) (w : Fin 4 → Fin 4) :
    (∏ j, dualNumberObj.mk (a (w j)) (b (w j))) = 0 := by
  rw [Fin.prod_univ_four]
  simp only [dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom, triple, zero_mul]
  · simp only [dualNumberObj.mk_sndHom]
    calc
      _ = (a (w 0) * a (w 1) * a (w 2)) * b (w 3) +
          (a (w 0) * a (w 1) * a (w 3)) * b (w 2) +
          (a (w 0) * a (w 2) * a (w 3)) * b (w 1) +
          (a (w 1) * a (w 2) * a (w 3)) * b (w 0) := by
            simp only [add_mul]
            ac_rfl
      _ = 0 := by simp only [triple, zero_mul, add_zero]

private theorem reflects32 (T : Type) (x : Fin 4 → (T ⟶ E))
    (hx : ∀ w : Fin 4 → Fin 4, (∏ j, x (w j) ≫ (aug S).hom) = 0)
    (w : Fin 4 → Fin 4) : (∏ j, x (w j)) = 0 := by
  let a (i : Fin 4) := x i ≫ dualNumberObj.fstHom S
  let b (i : Fin 4) := x i ≫ dualNumberObj.sndHom S
  have entries (i : Fin 4) : x i = dualNumberObj.mk (a i) (b i) :=
    (dualNumberObj.mk_fstHom_sndHom (x i)).symm
  have divisible (i : Fin 4) (t : T) : 4 ∣ a i t := by
    have h := hx (fun _ ↦ i)
    rw [Fin.prod_univ_four] at h
    have ht := ConcreteCategory.congr_hom h t
    change a i t * a i t * a i t * a i t = 0 at ht
    refine ⟨(((a i t).val / 4 : ℕ) : S), ?_⟩
    exact (by decide : ∀ v : S, v * v * v * v = 0 → v = 4 * ((v.val / 4 : ℕ) : S)) _ ht
  have triple (i j l : Fin 4) : a i * a j * a l = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    change a i t * a j t * a l t = 0
    obtain ⟨r, hr⟩ := divisible i t
    obtain ⟨s, hs⟩ := divisible j t
    obtain ⟨u, hu⟩ := divisible l t
    rw [hr, hs, hu]
    calc
      _ = (4 : S) ^ 3 * (r * s * u) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
      _ = 0 := by rw [show (4 : S) ^ 3 = 0 by decide, zero_mul]
  simpa only [entries] using quartics32 a b triple w

private theorem nativePullback32 : IsPullback (map 3 4 (aug S)) (inc[E]) (inc[S]) (power[S]) :=
  (isPullback_map_iff_reflects_words 3 4 (aug S)).2 reflects32

private def goodScalars : Fin 4 → S := ![4, 12, 20, 28]
private def goodDirections : Fin 4 → S := ![1, 3, 5, 7]
private def scalar32 (i : Fin 4) : P ⟶ S := ↾fun _ ↦ goodScalars i
private def epsilon32 (i : Fin 4) : P ⟶ S := ↾fun _ ↦ goodDirections i
private def good (i : Fin 4) : P ⟶ E := dualNumberObj.mk (scalar32 i) (epsilon32 i)
private theorem triple32 (i j l : Fin 4) : scalar32 i * scalar32 j * scalar32 l = 0 :=
  ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦
    (by decide : ∀ i j l, goodScalars i * goodScalars j * goodScalars l = 0) i j l
private theorem scalarWords32 (w : Fin 4 → Fin 4) : (∏ j, scalar32 (w j)) = 0 := by
  rw [Fin.prod_univ_four, triple32, zero_mul]
private theorem goodWords (w : Fin 4 → Fin 4) : (∏ j, good (w j)) = 0 :=
  quartics32 scalar32 epsilon32 triple32 w
private def goodLift : P ⟶ L E := lift E 3 4 good goodWords
private def goodTarget : P ⟶ L S := lift S 3 4 scalar32 scalarWords32

example : (scalar32 0 * scalar32 1) PUnit.unit = 16 := rfl

example : goodLift ≫ inc[E] = Pi.lift good := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc goodLift (inc[E]) (Pi.π _ i)).trans
    ((lift_coord E 3 4 good goodWords i).trans (Pi.lift_comp_π good i).symm)

example : goodLift ≫ map 3 4 (aug S) = goodTarget := by
  apply hom_ext S 3 4
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, goodLift, goodTarget, lift_coord, lift_coord]
  exact dualNumberObj.mk_fstHom _ _

example : (goodLift ≫ coord E 3 4 0) PUnit.unit = ((4, 1) : S × S) ∧
    (goodLift ≫ coord E 3 4 1) PUnit.unit = (12, 3) ∧
    (goodLift ≫ coord E 3 4 2) PUnit.unit = (20, 5) ∧
    (goodLift ≫ coord E 3 4 3) PUnit.unit = (28, 7) := by
  simp only [goodLift, lift_coord]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem threshold32 : IsPullback (map 3 4 (aug S)) (inc[E]) (inc[S]) (power[S]) :=
  (isPullback_dualAugmentation_highArity_primePower_iff (p := 2) (e := 5) Nat.prime_two
    (by decide) 3 0 (by decide) (evaluate S)).2 (by decide)

end HigherTupleDualHighArityPrimePowerTests
