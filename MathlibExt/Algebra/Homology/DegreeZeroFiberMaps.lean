/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.NativeCoefficientHomology
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitSingle
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual degree-zero shifted-cone maps and their native cokernel homology

A commuting square of original coefficient morphisms induces the native cone
map of their single-degree complexes and the native shift by minus one. Both
degree charts commute with the original square. The H¹ quotient equation fixes
its actual homology map as the induced map of the original cokernels.

The comparison uses the existing degree-zero fiber and its constructed H¹
isomorphism. In particular the native differential is still minus the original
morphism; the target component of its cokernel comparison has no extra sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.DegreeZeroFiberMaps

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y')

private theorem predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- The original square on native single-degree complexes. -/
def arrowMap (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    Arrow.mk ((single C (ComplexShape.up ℤ) 0).map f) ⟶
      Arrow.mk ((single C (ComplexShape.up ℤ) 0).map g) :=
  Arrow.homMk ((single C (ComplexShape.up ℤ) 0).map a)
    ((single C (ComplexShape.up ℤ) 0).map b) (by
      rw [← Functor.map_comp, ← Functor.map_comp, h])

/-- The actual native shifted-cone map of this original square. -/
def map (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    degreeZeroFiber f ⟶ degreeZeroFiber g :=
  (CochainComplex.shiftFunctor C (-1)).map
    (homotopyCofiber.mapArrowHom
      ((single C (ComplexShape.up ℤ) 0).map f)
      ((single C (ComplexShape.up ℤ) 0).map g) predecessor (arrowMap f g a b h))

/-- The first native cone projection gives the source map in degree zero. -/
@[reassoc]
theorem map_zero_chart (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    (map f g a b h).f 0 ≫ (degreeZeroFiberZeroIso g).hom =
      (degreeZeroFiberZeroIso f).hom ≫ a := by
  change (homotopyCofiber.mapArrowHom
    ((single C (ComplexShape.up ℤ) 0).map f)
    ((single C (ComplexShape.up ℤ) 0).map g) predecessor (arrowMap f g a b h)).f (-1) ≫
      (mappingCone.fst ((single C (ComplexShape.up ℤ) 0).map g)).1.v (-1) 0 (by omega) ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 X').hom = _
  rw [mappingCone.mapArrowHom_first_assoc]
  change (mappingCone.fst ((single C (ComplexShape.up ℤ) 0).map f)).1.v (-1) 0 (by omega) ≫
    (((single C (ComplexShape.up ℤ) 0).map a).f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 X').hom) = _
  simp only [single_map_f_self, degreeZeroFiberZeroIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The second native cone projection gives the target map in degree one. -/
@[reassoc]
theorem map_one_chart (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    (map f g a b h).f 1 ≫ (degreeZeroFiberOneIso g).hom =
      (degreeZeroFiberOneIso f).hom ≫ b := by
  change (homotopyCofiber.mapArrowHom
    ((single C (ComplexShape.up ℤ) 0).map f)
    ((single C (ComplexShape.up ℤ) 0).map g) predecessor (arrowMap f g a b h)).f 0 ≫
      (mappingCone.snd ((single C (ComplexShape.up ℤ) 0).map g)).v 0 0 rfl ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 Y').hom = _
  rw [mappingCone.mapArrowHom_second_assoc]
  change (mappingCone.snd ((single C (ComplexShape.up ℤ) 0).map f)).v 0 0 rfl ≫
    (((single C (ComplexShape.up ℤ) 0).map b).f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 Y').hom) = _
  simp only [single_map_f_self, degreeZeroFiberOneIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem one_chart_inv_map (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    (degreeZeroFiberOneIso f).inv ≫ (map f g a b h).f 1 =
      b ≫ (degreeZeroFiberOneIso g).inv := by
  apply (cancel_mono (degreeZeroFiberOneIso g).hom).1
  rw [Category.assoc, map_one_chart, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual next differential vanishes because its actual target degree is zero. -/
theorem next_zero : (degreeZeroFiber f).d 1 2 = 0 :=
  (isZero_degreeZeroFiber_X f 2 (by omega) (by omega)).eq_of_tgt _ _

/-- The original differential-cokernel comparison retains the target chart,
including the native shift sign in its source map. -/
@[reassoc]
theorem differential_cokernel_projection :
    cokernel.π ((degreeZeroFiber f).d 0 1) ≫ (degreeZeroFiberCokernelIso f).hom =
      (degreeZeroFiberOneIso f).hom ≫ cokernel.π f := by
  simp only [degreeZeroFiberCokernelIso, Iso.trans_hom, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Iso.refl_hom,
    Category.id_comp]

/-- The original constructed H¹ comparison uses precisely the native
homology inclusion and opcycle cokernel. -/
theorem homologyOneIso_factorization :
    (degreeZeroFiberHomologyOneIso f).hom =
      (NativeHomologyOne.cokernelIso (degreeZeroFiber f) (next_zero f)).hom ≫
        (degreeZeroFiberCokernelIso f).hom := by
  simp only [degreeZeroFiberHomologyOneIso, NativeHomologyOne.cokernelIso,
    NativeHomologyOne.opcyclesIso, NativeHomologyOne.opcyclesCokernelIso,
    Iso.trans_hom, Category.assoc]

/-- The actual target object projects to native H¹ through the original degree chart. -/
def π : Y ⟶ (degreeZeroFiber f).homology 1 :=
  (degreeZeroFiberOneIso f).inv ≫ NativeHomologyOne.π (degreeZeroFiber f) (next_zero f)

instance π_epi : Epi (π f) := by
  dsimp only [π]
  infer_instance

/-- The original H¹ isomorphism sends this actual quotient to the original
morphism cokernel quotient, with no replacement map or sign. -/
@[reassoc]
theorem π_homologyOneIso_hom :
    π f ≫ (degreeZeroFiberHomologyOneIso f).hom = cokernel.π f := by
  rw [π, homologyOneIso_factorization]
  simp only [Category.assoc, NativeHomologyOne.π_cokernelIso_hom_assoc,
    differential_cokernel_projection, Iso.inv_hom_id_assoc]

/-- Actual fiber homology maps retain the literal original square at the quotient. -/
@[reassoc]
theorem π_map (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    π f ≫ homologyMap (map f g a b h) 1 = b ≫ π g := by
  rw [π, Category.assoc,
    NativeHomologyOne.π_naturality (next_zero f) (next_zero g) (map f g a b h),
    ← Category.assoc, one_chart_inv_map, Category.assoc]; rfl

/-- The actual homology map of the native shifted-cone square agrees with the
native map of the original cokernels under the original chosen comparison. -/
@[reassoc]
theorem homologyOneIso_naturality (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g) :
    homologyMap (map f g a b h) 1 ≫ (degreeZeroFiberHomologyOneIso g).hom =
      (degreeZeroFiberHomologyOneIso f).hom ≫ cokernel.map f g a b h := by
  apply (cancel_epi (π f)).1
  rw [π_map_assoc, π_homologyOneIso_hom,
    π_homologyOneIso_hom_assoc, cokernel.map, cokernel.π_desc]

end CochainComplex.DegreeZeroFiberMaps
