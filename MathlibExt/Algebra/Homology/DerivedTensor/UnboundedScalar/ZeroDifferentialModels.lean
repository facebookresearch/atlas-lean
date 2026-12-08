/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.SourceAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Genuine arbitrary-unbounded zero-differential source models and their homology

Every integer-indexed family of projective objects gives an actual K-projective
zero-differential complex, without a bound or local-finiteness assumption. Native
zero-map short-complex homology data compute its homology in every degree. Actual
degreewise maps and additive scalar extension respect this computation.

These are concrete unbounded inputs, not a replacement-existence theorem for general
complexes with nonzero differential. They supply useful integral scalar clients of
the arbitrary-unbounded transport and full-derived conditional model factory.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC u

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The actual integer-indexed zero-differential complex on an arbitrary family of objects. -/
def zeroDifferentialComplex (X : ℤ → C) : CochainComplex C ℤ where
  X := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [Limits.zero_comp]

/-- Every degreewise map is an actual map of these zero-differential complexes. -/
def zeroDifferentialComplexMap {X Y : ℤ → C} (φ : ∀ n, X n ⟶ Y n) :
    zeroDifferentialComplex X ⟶ zeroDifferentialComplex Y where
  f := φ
  comm' _ _ _ := by simp only [zeroDifferentialComplex, Limits.comp_zero, Limits.zero_comp]

/-- The independent projective lifts give genuine K-projectivity, with arbitrary integer support. -/
theorem zeroDifferentialComplex_isKProjective (X : ℤ → C) [∀ n, Projective (X n)] :
    (zeroDifferentialComplex X).IsKProjective :=
  isKProjective_of_projective_zeroDifferential _ (fun _ _ => rfl)

/-- Native zero-map short-complex data identify every homology with its actual term. -/
def zeroDifferentialHomologyIso (K : CochainComplex C ℤ) (hK : ∀ i j, K.d i j = 0) (n : ℤ) :
    K.homology n ≅ K.X n :=
  (ShortComplex.LeftHomologyData.ofZeros (K.sc n) (hK _ _) (hK _ _)).homologyIso

/-- The native zero-differential homology coordinates are natural in actual cochain maps. -/
theorem zeroDifferentialHomologyIso_naturality
    {K L : CochainComplex C ℤ} (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    (φ : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap φ n ≫ (zeroDifferentialHomologyIso L hL n).hom =
      (zeroDifferentialHomologyIso K hK n).hom ≫ φ.f n := by
  let h₁ := ShortComplex.LeftHomologyData.ofZeros (K.sc n) (hK _ _) (hK _ _)
  let h₂ := ShortComplex.LeftHomologyData.ofZeros (L.sc n) (hL _ _) (hL _ _)
  let γ : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map φ) h₁ h₂ := {
    φK := φ.f n
    φH := φ.f n
    commi := by
      change φ.f n ≫ 𝟙 _ = 𝟙 _ ≫ φ.f n
      simp only [Category.comp_id, Category.id_comp]
    commf' := by simp only [h₁, h₂, ShortComplex.LeftHomologyData.ofZeros_f',
      Limits.zero_comp, Limits.comp_zero]
    commπ := by simp only [h₁, h₂, ShortComplex.LeftHomologyData.ofZeros,
      Category.id_comp, Category.comp_id] }
  exact γ.homologyMap_comm

end CochainComplex

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual arbitrary-unbounded projective zero-differential module model, with identity source QI. -/
def zeroDifferentialSourceModel (X : ℤ → ModuleCat.{u} R) [∀ n, Projective (X n)] :
    SourceModel (CochainComplex.zeroDifferentialComplex X) := by
  letI := CochainComplex.zeroDifferentialComplex_isKProjective X
  exact SourceModel.identity _

/-- Native scalar extension preserves the actual zero differential, with no scalar-flatness condition. -/
theorem scalarExtension_zeroDifferential (f : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : ∀ i j, K.d i j = 0) :
    ∀ i j, ((scalarComplexExtension f).obj K).d i j = 0 := by
  letI := BaseChange.extendModules_additive.{u, u, 0} f
  intro i j
  change (BaseChange.extendModules.{u, u, 0} f).map (K.d i j) = 0
  rw [hK, Functor.map_zero]

/-- Every scalar-extended zero-differential homology is its actual scalar-extended term. -/
def scalarZeroDifferentialHomologyIso (f : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : ∀ i j, K.d i j = 0) (n : ℤ) :
    ((scalarComplexExtension f).obj K).homology n ≅
      (BaseChange.extendModules.{u, u, 0} f).obj (K.X n) :=
  CochainComplex.zeroDifferentialHomologyIso _ (scalarExtension_zeroDifferential f K hK) n

end ModuleCat.DerivedTensor.UnboundedScalar
