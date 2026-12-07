/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusAcyclicComplex
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCompositeKInjectiveModelUnits

/-!
# Canonical units computed by bounded right-acyclic complexes

Right acyclicity is positive ordinary derived vanishing. For an additive
left-exact functor, the existing singleton unit computation earns degree zero
and the existing bounded acyclic-complex owner earns the whole native unit.
The public bounded-to-total comparison reads this as the actual total unit.

A quasi-isomorphic augmentation to such a bounded acyclic complex therefore
computes the canonical total derived object. The comparison retains the actual
mapped augmentation and original source/model maps. No intermediate unit or
whole-complex output isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (G : D ⥤ E) [G.Additive]

local notation "qD" => HomotopyCategory.quotient D (.up ℤ)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "LE" => (DerivedCategory.Qh : HomotopyCategory E (.up ℤ) ⥤ DerivedCategory E)
local notation "Gc" => G.mapHomologicalComplex (.up ℤ)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "ηG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit D
  (G.mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "PE" => (DerivedCategory.Plus.ι : DerivedCategory.Plus E ⥤ DerivedCategory E)

/-- Positive ordinary right-derived vanishing, with no unit comparison in the definition. -/
def PositiveRightDerivedAcyclic (X : D) : Prop :=
  ∀ n : ℕ, IsZero ((G.rightDerived (n + 1)).obj X)

theorem positiveRightDerivedAcyclic_of_isZero (X : D) (hX : IsZero X) :
    PositiveRightDerivedAcyclic G X :=
  fun n => (G.rightDerived (n + 1)).map_isZero hX

/-- The old injective condition implies positive right acyclicity by the native ordinary computation. -/
theorem positiveRightDerivedAcyclic_of_injective (X : D) [Injective X] :
    PositiveRightDerivedAcyclic G X :=
  fun n => G.isZero_rightDerived_obj_injective_succ X n

theorem positiveRightDerivedAcyclic_of_iso {X Y : D} (e : X ≅ Y)
    (hX : PositiveRightDerivedAcyclic G X) : PositiveRightDerivedAcyclic G Y :=
  fun n => IsZero.of_iso (hX n) ((G.rightDerived (n + 1)).mapIso e).symm

variable [PreservesFiniteLimits G]

/-- Positive vanishing earns the actual native singleton unit, including its degree-zero component. -/
theorem boundedRightAcyclic_single_unit_isIso
    (X : D) (hX : PositiveRightDerivedAcyclic G X) :
    IsIso (G.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor D 0).obj X)) :=
  G.isIso_rightDerivedFunctorPlusUnith_single_of_acyclic X hX

/-- The existing finite-truncation computation earns the actual bounded whole-complex unit. -/
theorem boundedRightAcyclic_plus_unit_isIso
    (K : CochainComplex D ℤ) (hK : CochainComplex.plus D K)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (K.X i)) :
    IsIso (G.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient D).obj ⟨K, hK⟩)) :=
  G.isIso_rightDerivedFunctorPlusUnith_of_acyclic K hK hacy

/-- The actual public bounded-to-total unit equation reads the same computation in the total functor. -/
theorem boundedRightAcyclic_homotopy_unit_isIso
    (K : CochainComplex D ℤ) (hK : CochainComplex.plus D K)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (K.X i)) :
    IsIso (ηG.app (qD.obj K)) := by
  let H := (HomotopyCategory.Plus.quotient D).obj (⟨K, hK⟩ : CochainComplex.Plus D)
  letI := boundedRightAcyclic_plus_unit_isIso G K hK hacy
  have hu := G.rightDerivedFunctorPlusTotalIso_unit_app H
  change IsIso (ηG.app H.obj)
  rw [← hu]
  infer_instance

/-- The same canonical cochain unit is invertible on the actual bounded acyclic complex. -/
theorem boundedRightAcyclic_cochain_unit_isIso
    (K : CochainComplex D ℤ) (hK : CochainComplex.plus D K)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (K.X i)) :
    IsIso (G.canonicalTotalRightDerivedComplexUnit K) := by
  letI := boundedRightAcyclic_homotopy_unit_isIso G K hK hacy
  dsimp only [canonicalTotalRightDerivedComplexUnit]
  infer_instance

/-- The comparison is constructed from the actual earned canonical unit. -/
def boundedRightAcyclicCanonicalModelIso
    (K : CochainComplex D ℤ) (hK : CochainComplex.plus D K)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (K.X i)) :
    DerivedCategory.Q.obj (Gc.obj K) ≅ RG.obj (DerivedCategory.Q.obj K) := by
  letI := boundedRightAcyclic_cochain_unit_isIso G K hK hacy
  exact asIso (G.canonicalTotalRightDerivedComplexUnit K)

/-- An actual quasi-isomorphic source augmentation gives an acyclic model for the original input. -/
def boundedRightAcyclicAugmentationModelIso
    {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) :
    DerivedCategory.Q.obj (Gc.obj J) ≅ RG.obj (DerivedCategory.Q.obj K) := by
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  exact boundedRightAcyclicCanonicalModelIso G J hJ hacy ≪≫
    (RG.mapIso (asIso (DerivedCategory.Q.map u))).symm

/-- The actual localized augmentation retains the earned unit on the acyclic model. -/
@[reassoc]
theorem boundedRightAcyclicAugmentationModelIso_localized_unit
    {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) :
    (boundedRightAcyclicAugmentationModelIso G u hJ hacy).hom ≫
        RG.map (DerivedCategory.Q.map u) = G.canonicalTotalRightDerivedComplexUnit J := by
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  change G.canonicalTotalRightDerivedComplexUnit J ≫
    RG.map (inv (DerivedCategory.Q.map u)) ≫ RG.map (DerivedCategory.Q.map u) = _
  rw [← RG.map_comp, IsIso.inv_hom_id, RG.map_id, Category.comp_id]

/-- The original mapped augmentation is the original canonical unit, without assuming it is a QI after G. -/
@[reassoc]
theorem boundedRightAcyclicAugmentationModelIso_unit
    {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) :
    DerivedCategory.Q.map (Gc.map u) ≫
        (boundedRightAcyclicAugmentationModelIso G u hJ hacy).hom =
      G.canonicalTotalRightDerivedComplexUnit K := by
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  apply (cancel_mono (RG.map (DerivedCategory.Q.map u))).1
  rw [Category.assoc, boundedRightAcyclicAugmentationModelIso_localized_unit]
  exact canonicalComplexUnit_original_map_square G u

/-- Original source/model maps preserve the same computed acyclic augmentation comparison. -/
@[reassoc]
theorem boundedRightAcyclicAugmentationModelIso_naturality
    {K L J J' : CochainComplex D ℤ} (f : K ⟶ L) (t : J ⟶ J')
    (u : K ⟶ J) (v : L ⟶ J') [QuasiIso u] [QuasiIso v]
    (hJ : CochainComplex.plus D J) (hJ' : CochainComplex.plus D J')
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i))
    (hacy' : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J'.X i)) (h : u ≫ t = f ≫ v) :
    DerivedCategory.Q.map (Gc.map t) ≫
        (boundedRightAcyclicAugmentationModelIso G v hJ' hacy').hom =
      (boundedRightAcyclicAugmentationModelIso G u hJ hacy).hom ≫ RG.map (DerivedCategory.Q.map f) := by
  letI : IsIso (DerivedCategory.Q.map v) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso v).2 inferInstance
  apply (cancel_mono (RG.map (DerivedCategory.Q.map v))).1
  rw [Category.assoc, boundedRightAcyclicAugmentationModelIso_localized_unit,
    canonicalComplexUnit_original_map_square, Category.assoc, ← RG.map_comp,
    ← DerivedCategory.Q.map_comp, ← h, DerivedCategory.Q.map_comp, RG.map_comp,
    ← Category.assoc, boundedRightAcyclicAugmentationModelIso_localized_unit]

end CategoryTheory.Functor
