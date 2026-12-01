/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Adjunction.Lifting.Left

/-!
# The free-monoid counit is a regular epimorphism

This proof applies to the actual free-forgetful adjunction for internal
monoids. It descends a coequalizing monoid map by the underlying adjunction
unit, and proves that descent preserves the unit and multiplication using
the split underlying counit. No monadicity hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {L : C ⥤ Mon C} (adj : L ⊣ Mon.forget C)

/-- A primitive, reducible view of the original forgetful functor. -/
abbrev forgetCarrierFunctor : Mon C ⥤ C where
  obj A := A.X
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forgetCarrierFunctor_eq : forgetCarrierFunctor (C := C) = Mon.forget C := rfl

/-- The actual free-forgetful counit is the coequalizer of its canonical
reflexive pair of free maps. -/
def forgetCounitRegularEpiOfCarrierFunctor
    (adj : L ⊣ forgetCarrierFunctor (C := C)) (M : Mon C) :
    RegularEpi (adj.counit.app M) where
  W := L.obj ((L.obj M.X).X)
  left := L.map (adj.counit.app M).hom
  right := adj.counit.app (L.obj M.X)
  w := adj.counit_naturality (adj.counit.app M)
  isColimit := by
    apply Cofork.IsColimit.mk'
    intro s
    let p : (L.obj M.X).X ⟶ M.X := (adj.counit.app M).hom
    let t : M.X ⟶ (L.obj M.X).X := adj.unit.app M.X
    let k : M.X ⟶ s.pt.X := t ≫ s.π.hom
    have hp : @IsMonHom C _ _ (L.obj M.X).X M.X
        (L.obj M.X).mon M.mon p := (adj.counit.app M).isMonHom_hom
    have hs : @IsMonHom C _ _ (L.obj M.X).X s.pt.X
        (L.obj M.X).mon s.pt.mon s.π.hom := s.π.isMonHom_hom
    have hpOne : (L.obj M.X).mon.one ≫ p = M.mon.one := hp.one_hom
    have hpMul : (L.obj M.X).mon.mul ≫ p = (p ⊗ₘ p) ≫ M.mon.mul := hp.mul_hom
    have hsOne : (L.obj M.X).mon.one ≫ s.π.hom = s.pt.mon.one := hs.one_hom
    have hsMul : (L.obj M.X).mon.mul ≫ s.π.hom =
        (s.π.hom ⊗ₘ s.π.hom) ≫ s.pt.mon.mul := hs.mul_hom
    have htp : t ≫ p = 𝟙 M.X := adj.right_triangle_components M
    let : IsSplitEpi p := ⟨⟨{ section_ := t, id := htp }⟩⟩
    let : IsSplitEpi (p ⊗ₘ p) :=
      ⟨⟨{ section_ := t ⊗ₘ t,
           id := by rw [tensorHom_comp_tensorHom, htp, id_tensorHom_id] }⟩⟩
    have hpk : p ≫ k = s.π.hom := by
      have h := congrArg Mon.Hom.hom s.condition
      change (L.map p).hom ≫ s.π.hom =
        (adj.counit.app (L.obj M.X)).hom ≫ s.π.hom at h
      have hn := (adj.unit.naturality p).symm
      have ht := adj.right_triangle_components (L.obj M.X)
      change adj.unit.app ((L.obj M.X).X) ≫
        (L.map p).hom = p ≫ t at hn
      change adj.unit.app ((L.obj M.X).X) ≫
        (adj.counit.app (L.obj M.X)).hom = 𝟙 _ at ht
      calc
        p ≫ k = (p ≫ t) ≫ s.π.hom := by dsimp [k]; rw [Category.assoc]
        _ = (adj.unit.app ((L.obj M.X).X) ≫ (L.map p).hom) ≫ s.π.hom :=
          congrArg (fun z => z ≫ s.π.hom) hn.symm
        _ = adj.unit.app ((L.obj M.X).X) ≫
            ((adj.counit.app (L.obj M.X)).hom ≫ s.π.hom) := by
          rw [Category.assoc, h]
        _ = s.π.hom := by rw [← Category.assoc, ht, Category.id_comp]
    have hkOne : M.mon.one ≫ k = s.pt.mon.one := by
      calc
        M.mon.one ≫ k = ((L.obj M.X).mon.one ≫ p) ≫ k :=
          congrArg (fun z => z ≫ k) hpOne.symm
        _ = (L.obj M.X).mon.one ≫ s.π.hom := by rw [Category.assoc, hpk]
        _ = s.pt.mon.one := hsOne
    have hkMul : M.mon.mul ≫ k = (k ⊗ₘ k) ≫ s.pt.mon.mul := by
      apply (cancel_epi (p ⊗ₘ p)).mp
      calc
        (p ⊗ₘ p) ≫ M.mon.mul ≫ k =
            ((L.obj M.X).mon.mul ≫ p) ≫ k := by
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (fun z => z ≫ k) hpMul.symm)
        _ = (L.obj M.X).mon.mul ≫ s.π.hom := by rw [Category.assoc, hpk]
        _ = (s.π.hom ⊗ₘ s.π.hom) ≫ s.pt.mon.mul := hsMul
        _ = ((p ≫ k) ⊗ₘ (p ≫ k)) ≫ s.pt.mon.mul := by rw [hpk]
        _ = (p ⊗ₘ p) ≫ (k ⊗ₘ k) ≫ s.pt.mon.mul := by
          exact (tensorHom_comp_tensorHom_assoc p p k k s.pt.mon.mul).symm
    refine ⟨Mon.Hom.mk' k hkOne hkMul, ?_, ?_⟩
    · apply Mon.Hom.ext
      exact hpk
    · intro m hm
      apply Mon.Hom.ext
      apply (cancel_epi p).mp
      exact (congrArg Mon.Hom.hom hm).trans hpk.symm

/-- The actual free-forgetful counit is its canonical reflexive
coequalizer, with the original carrier functor and original counit retained. -/
def forgetCounitRegularEpi (M : Mon C) : RegularEpi (adj.counit.app M) := by
  let adj0 : L ⊣ forgetCarrierFunctor (C := C) := by
    rw [forgetCarrierFunctor_eq]
    exact adj
  exact forgetCounitRegularEpiOfCarrierFunctor adj0 M

end CategoryTheory.Mon

end
