/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricLogGhosts

/-!
# The characteristic stalk map of a log-scheme morphism

The log map and the ring map agree on units. Thus composing the log map with
sharpening on the source descends through the target characteristic sheaf.
At a geometric point we take germs at the actual lifts to base-changed étale
neighborhoods. No chart or integrality hypothesis is needed.

References: Borne and Vistoli, *Parabolic sheaves on logarithmic schemes*,
§3.1 (arXiv:1001.0466v2); Gross and Siebert, *Logarithmic Gromov–Witten
invariants*, Conventions and §1.5 (arXiv:1102.4322v2).
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry LogStructures GeometricLogGhosts

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

variable [InverseImageTheory.{0}] {X Y : LogScheme.{0}} (f : EtaleLogSchemes.Hom X Y)

private abbrev pushMon := (etaleBaseChange f.map).sheafPushforwardContinuous CommMonCat.{1}
  Y.scheme.smallEtaleTopology X.scheme.smallEtaleTopology

private abbrev unitSharp : units Y.scheme.smallEtaleTopology (structureRing Y.scheme) ⟶
    (pushMon f).obj (units X.scheme.smallEtaleTopology (structureRing X.scheme)) :=
  (sheafCompose Y.scheme.smallEtaleTopology unitFunctor.{1}).map
    ((ringMonoidsFunctor Y.scheme.smallEtaleTopology).map (ringSharp f.map))

private theorem onUnits : unitMap _ Y.log ≫ monoidSharp f =
    unitSharp f ≫ (pushMon f).map (unitMap _ X.log) := by
  let adj := largeAdjunction f.map
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_right_symm]
  apply factorThroughUnits
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm]
  apply congrArg
  rw [Category.assoc, show monoidSharp f ≫ (pushMon f).map (alpha _ X.log) =
    alpha _ Y.log ≫ (ringMonoidsFunctor _).map (ringSharp f.map) from f.logMap.w,
    ← Category.assoc, unitMap_alpha]
  ext U u
  rfl

private def sheafSharp : characteristic _ Y.log ⟶ (pushMon f).obj (characteristic _ X.log) :=
  let t := terminalIsTerminal.isTerminalObj (pushMon f) _
  pushout.desc (monoidSharp f ≫ (pushMon f).map (characteristicMap _ X.log))
    (t.from _ ≫ (pushMon f).map (pushout.inr (unitMap _ X.log) (terminal.from _))) (by
      rw [← Category.assoc, onUnits, Category.assoc, ← Functor.map_comp, characteristicMap,
        pushout.condition, Functor.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (t.hom_ext _ _))

private theorem sheafSharp_generator : characteristicMap _ Y.log ≫ sheafSharp f =
    monoidSharp f ≫ (pushMon f).map (characteristicMap _ X.log) := pushout.inl_desc ..

omit [InverseImageTheory] in
private theorem lift_natural {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.scheme) {U V : Y.scheme.Etale} (i : U ⟶ V)
    (a : (point (x ≫ f.map)).fiber.obj U) :
    (point x).fiber.map ((etaleBaseChange f.map).map i) (geometricLift f.map x U a) =
      geometricLift f.map x V ((point (x ≫ f.map)).fiber.map i a) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (pullback.lift a.left x _ ≫ ((etaleBaseChange f.map).map i).left) ≫
        projection f.map V = _
    rw [Category.assoc, projection_naturality, ← Category.assoc, pullback.lift_fst]
    exact (pullback.lift_fst ..).symm
  · exact (Over.w ((point x).fiber.map ((etaleBaseChange f.map).map i)
        (geometricLift f.map x U a))).trans
        (Over.w (geometricLift f.map x V ((point (x ≫ f.map)).fiber.map i a))).symm

private def stalkSharp {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme) :
    ghost Y (x ≫ f.map) ⟶ ghost X x :=
  (point (x ≫ f.map)).presheafFiberDesc (fun U a ↦ (sheafSharp f).hom.app (op U) ≫
    (point x).toPresheafFiber _ (geometricLift f.map x U a) (characteristic _ X.log).obj) (by
      intro U V i a
      change (characteristic _ Y.log).obj.map i.op ≫ (sheafSharp f).hom.app (op U) ≫ _ = _
      rw [← Category.assoc, (sheafSharp f).hom.naturality i.op, Category.assoc]
      change _ ≫ (characteristic _ X.log).obj.map ((etaleBaseChange f.map).map i).op ≫ _ = _
      rw [(point x).toPresheafFiber_w, lift_natural])

/-- A log-scheme morphism induces a map from the geometric characteristic monoid at the
image point to that at the source point. It sends the characteristic class of each étale
log-section germ to the class of its pullback at the canonical lift. -/
public def geometricGhostMap (X Y : LogScheme.{0}) (f : EtaleLogSchemes.Hom X Y)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme) : GhostMap f x where
  map := stalkSharp f x
  normalization U a m := by
    have h : (point (x ≫ f.map)).toPresheafFiber U a (characteristic _ Y.log).obj ≫
        stalkSharp f x = (sheafSharp f).hom.app (op U) ≫ (point x).toPresheafFiber _
          (geometricLift f.map x U a) (characteristic _ X.log).obj := by
      simp only [stalkSharp, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
    have hs := congrArg (fun k : monoid _ Y.log ⟶ (pushMon f).obj (characteristic _ X.log) ↦
      k.hom.app (op U)) (sheafSharp_generator f)
    exact (congrArg (fun k ↦ k.hom ((characteristicMap _ Y.log).hom.app (op U) m)) h).trans
      (congrArg (fun k ↦ ((point x).toPresheafFiber _ (geometricLift f.map x U a)
        (characteristic _ X.log).obj).hom (k.hom m)) hs)
