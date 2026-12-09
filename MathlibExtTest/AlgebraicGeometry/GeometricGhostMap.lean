/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricGhostMap
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # Tests for geometric characteristic monoid maps -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GeometricLogGhosts EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry LogStructures

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

variable [InverseImageTheory.{0}] (X Y : LogScheme.{0}) (f : EtaleLogSchemes.Hom X Y)
  (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)

-- Refining the étale neighborhood and restricting the log section does not change its image.
example {U V : Y.scheme.Etale} (i : U ⟶ V) (a : (point (x ≫ f.map)).fiber.obj U)
    (m : (monoid _ Y.log).obj.obj (op V)) :
    (geometricGhostMap X Y f Ω x).map.hom
      (((point (x ≫ f.map)).toPresheafFiber U a (characteristic _ Y.log).obj).hom
        ((characteristicMap _ Y.log).hom.app (op U) ((monoid _ Y.log).obj.map i.op m))) =
      ((point x).toPresheafFiber _
        (geometricLift f.map x V ((point (x ≫ f.map)).fiber.map i a))
        (characteristic _ X.log).obj).hom
          ((characteristicMap _ X.log).hom.app (op ((etaleBaseChange f.map).obj V))
            ((monoidSharp f).hom.app (op V) m)) := by
  rw [← (geometricGhostMap X Y f Ω x).normalization V _ m]
  apply congrArg
  have h := NatTrans.naturality_apply (characteristicMap _ Y.log).hom i.op m
  rw [h]
  exact ConcreteCategory.congr_hom ((point (x ≫ f.map)).toPresheafFiber_w i a
    (characteristic _ Y.log).obj) _

-- Every normalized candidate is this same map, not just some homomorphism between the stalks.
example (g : GhostMap f x) : g.map = (geometricGhostMap X Y f Ω x).map := by
  let J := Y.scheme.smallEtaleTopology
  let F := (point (x ≫ f.map)).sheafFiber (A := CommMonCat.{1})
  let t := terminal.from (units J (structureRing Y.scheme))
  let s : ⊤_ (MonoidSheaf J) ⟶ units J (structureRing Y.scheme) :=
    ⟨{ app := fun _ ↦ CommMonCat.ofHom 1
       naturality := by
         intro U V i
         ext m
         exact ((units J (structureRing Y.scheme)).obj.map i).hom.map_one.symm }⟩
  have : IsSplitEpi t := ⟨⟨s, terminal.hom_ext _ _⟩⟩
  have : Epi (characteristicMap J Y.log) := by
    unfold characteristicMap
    infer_instance
  apply (cancel_epi (F.map (characteristicMap J Y.log))).1
  apply (point (x ≫ f.map)).presheafFiber_hom_ext
  intro U a
  change _ ≫ (point (x ≫ f.map)).presheafFiber.map (characteristicMap J Y.log).hom ≫ _ =
    _ ≫ (point (x ≫ f.map)).presheafFiber.map (characteristicMap J Y.log).hom ≫ _
  simp only [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  apply CommMonCat.hom_ext
  apply MonoidHom.ext
  intro m
  exact (g.normalization U a m).trans ((geometricGhostMap X Y f Ω x).normalization U a m).symm
