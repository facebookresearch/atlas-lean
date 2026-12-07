/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.Precylinder
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject

/-!
# Native path objects of termwise injective K-injective complexes

The original native path-object inclusion is a homotopy equivalence.
It consequently preserves native K-injectivity and is a quasi-isomorphism.
Lift a termwise injective complex through the native injective-object
subcategory; the canonical additive path comparison then gives injectivity
of every actual native path-object degree.

The native K-injective derived homotopy-class bijection also reflects actual
derived-map equality to a chosen native homotopy. These are the concrete
path and equality inputs for the cochain-model localization theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.KInjectiveNativePaths

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem next : ∀ i : ℤ, ∃ j, (ComplexShape.up ℤ).Rel i j := fun i => ⟨i + 1, rfl⟩

def homotopyEquiv (J : CochainComplex C ℤ) : HomotopyEquiv J J.pathObject :=
  HomologicalComplex.pathObject.homotopyEquiv J next

theorem path_isKInjective (J : CochainComplex C ℤ) [J.IsKInjective] : J.pathObject.IsKInjective :=
  (homotopyEquiv J).isKInjective

theorem inclusion_quasiIso (J : CochainComplex C ℤ) : QuasiIso (HomologicalComplex.pathObject.ι J) :=
  homotopyEquivalences_le_quasiIso C (ComplexShape.up ℤ) _ ⟨homotopyEquiv J, rfl⟩

/-- The native injective-subcategory lift and canonical additive path
comparison earn injectivity of this exact path degree. -/
theorem path_degree_injective (J : CochainComplex C ℤ) [∀ n : ℤ, Injective (J.X n)] (i : ℤ) :
    Injective (J.pathObject.X i) := by
  let L := HomologicalComplex.liftObjectProperty (isInjective C) J (fun n => inferInstance)
  let e := HomologicalComplex.pathObject.mapHomologicalComplexObjIso L (InjectiveObject.ι C) next
  have h : Injective
      ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.pathObject).X i) := by
    infer_instance
  exact Injective.of_iso ((eval C (ComplexShape.up ℤ) i).mapIso e) h

section Derived

variable [HasDerivedCategory C] {I J : CochainComplex C ℤ} [J.IsKInjective]

/-- Actual native derived equality into a K-injective target gives a native
cochain homotopy, through the native target map bijection. -/
def homotopyOfQEquality (f g : I ⟶ J) (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Homotopy f g := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  have he : DerivedCategory.Qh.map (Q.map f) = DerivedCategory.Qh.map (Q.map g) := by
    apply (cancel_mono (e.hom.app J)).1
    rw [e.hom.naturality f, e.hom.naturality g, h]
  exact HomotopyCategory.homotopyOfEq f g
    ((CochainComplex.IsKInjective.Qh_map_bijective (Q.obj I) J).injective he)

end Derived

end CochainComplex.KInjectiveNativePaths
