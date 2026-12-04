/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.SSetIhomDeformation
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.SphereFaceCorrection

/-!
# Clients of the original simplicial pullback-Hom and deformation maps

The maps retain both pullback projections, stationarity on the given
subcomplex, the original mapping-path section, and every unaffected face.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

example {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) [Mono i] [Fibration p] :
    Fibration (SSet.ihomToPullback i p) :=
  SSet.fibration_ihomToPullback i p

example {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    {t : A ⟶ X} {b : B ⟶ Y} (sq : CommSq t i p b) :
    (pullback.fst ((ihom A).map p) ((pre i).app Y)).app _
        (SSet.ihomToPullbackTgt₀Mk sq) = (SSet.ihom₀Equiv A X).symm t :=
  SSet.pullback_fst_app_ihomToPullbackTgt₀Mk sq

example {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    {t : A ⟶ X} {b : B ⟶ Y} (sq : CommSq t i p b) :
    (pullback.snd ((ihom A).map p) ((pre i).app Y)).app _
        (SSet.ihomToPullbackTgt₀Mk sq) = (SSet.ihom₀Equiv B Y).symm b :=
  SSet.pullback_snd_app_ihomToPullbackTgt₀Mk sq

example {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    {t : A ⟶ X} {b : B ⟶ Y} (sq : CommSq t i p b)
    (a : ((ihom B).obj X) _⦋0⦌) :
    a ∈ (SSet.Subcomplex.fiber (SSet.ihomToPullback i p)
        (SSet.ihomToPullbackTgt₀Mk sq)).obj (Opposite.op ⦋0⦌) ↔
      i ≫ SSet.ihom₀Equiv B X a = t ∧ SSet.ihom₀Equiv B X a ≫ p = b :=
  SSet.mem_fiber_ihomToPullback_zero_iff sq a

example {X Y : SSet.{u}} {f g : X ⟶ Y} {S : X.Subcomplex}
    (H : SSet.HomotopyRel f g S) :
    (S.ι ▷ (Δ[1] : SSet.{u})) ≫ H.h =
      CartesianMonoidalCategory.fst (S : SSet.{u}) (Δ[1] : SSet.{u}) ≫ S.ι ≫ f :=
  SSet.HomotopyRel.stationary_eq H

example {X Y : SSet.{u}} {f : X ⟶ Y} (d : SSet.StrongDeformationRetract f) :
    f ≫ d.r = 𝟙 X :=
  d.retract

example {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.mappingPathSection f ≫ SSet.mappingPathRetract f = 𝟙 X :=
  SSet.mappingPathSection_comp_retract f

example {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.mappingPathSection f ≫ SSet.mappingPathEval f = f ≫ Y.constPath :=
  SSet.mappingPathSection_comp_eval f

example (n : ℕ) : SSet.anodyneExtensions.{u} (SSet.cylinderInclusion (n := n)) :=
  SSet.cylinderInclusion_mem_anodyneExtensions n

example {F : SSet.{u}} [SSet.KanComplex F] (m : ℕ) (k : Fin (m + 2))
    (w : (Δ[m + 1] : SSet.{u}) ⟶ F) (v : (Δ[m] : SSet.{u}) ⟶ F)
    (H : SSet.HomotopyRel (SSet.stdSimplex.δ k ≫ w) v (SSet.boundary m)) :
    ∃ w' : (Δ[m + 1] : SSet.{u}) ⟶ F,
      SSet.stdSimplex.δ k ≫ w' = v ∧
        ∀ j : Fin (m + 2), j ≠ k → SSet.stdSimplex.δ j ≫ w' = SSet.stdSimplex.δ j ≫ w :=
  SSet.KanComplex.exists_correct_face_of_HomotopyRel w v H
