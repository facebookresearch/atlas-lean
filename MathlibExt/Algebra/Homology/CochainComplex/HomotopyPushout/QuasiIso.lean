/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic
public import MathlibExt.Algebra.Homology.HomotopyCofiberQuasiIso

/-!
# Invariance under quasi-isomorphisms of spans

A strict map of spans whose three object maps are quasi-isomorphisms
induces a quasi-isomorphism of homotopy pushouts. The target biproduct map
is treated by the native additive homology functor, and the cone map uses
the existing mapping-cone quasi-isomorphism theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Quasi-isomorphisms on the two targets give a quasi-isomorphism on their
native biproduct map. -/
theorem targetMap_quasiIso {Y Z Y' Z' : CochainComplex C ℤ}
    (b : Y ⟶ Y') (c : Z ⟶ Z') (hb : QuasiIso b) (hc : QuasiIso c) :
    QuasiIso (targetMap b c) where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
    have hbn : IsIso (F.map b) := (quasiIsoAt_iff_isIso_homologyMap b n).1 (hb.quasiIsoAt n)
    have hcn : IsIso (F.map c) := (quasiIsoAt_iff_isIso_homologyMap c n).1 (hc.quasiIsoAt n)
    letI := hbn
    letI := hcn
    have h : F.map (targetMap b c) ≫ (F.mapBiprod Y' Z').hom =
        (F.mapBiprod Y Z).hom ≫ biprod.map (F.map b) (F.map c) := by
      apply biprod.hom_ext <;>
        simp [targetMap, Functor.mapBiprod_hom, Category.assoc, ← Functor.map_comp]
    have hi : IsIso (F.map (targetMap b c) ≫ (F.mapBiprod Y' Z').hom) := by
      rw [h]
      infer_instance
    letI := hi
    exact IsIso.of_isIso_comp_right (F.map (targetMap b c)) (F.mapBiprod Y' Z').hom

/-- A quasi-isomorphism on every object of a strict span map gives the
native quasi-isomorphism of signed-span cones. -/
theorem map_quasiIso {X Y Z X' Y' Z' : CochainComplex C ℤ}
    (f : X ⟶ Y) (g : X ⟶ Z) (f' : X' ⟶ Y') (g' : X' ⟶ Z')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')
    (ha : QuasiIso a) (hb : QuasiIso b) (hc : QuasiIso c) :
    QuasiIso (map f g f' g' a b c hf hg) :=
  mappingCone.quasiIso_map (signedSpanMap f g) (signedSpanMap f' g') a (targetMap b c)
    (signedSpanMap_targetMap f g f' g' a b c hf hg) ha (targetMap_quasiIso b c hb hc)

end CochainComplex.HomotopyPushout
