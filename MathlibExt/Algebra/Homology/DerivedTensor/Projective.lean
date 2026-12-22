/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.Model
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Projective complexes are K-flat relative to actual replacement data

An actual quasi-isomorphism L → K admits a section up to homotopy when K is K-projective.
For a K-flat replacement L of K, tensoring that homotopy retraction shows that K is K-flat.
Native bounded-projective K-projectivity therefore supplies the K-flat input for an actual
bounded-above projective complex, using the same actual replacement data as the tensor model.

The argument does not assume projectivity of the replacement, coefficient flatness, a
tensor-comparison isomorphism, or a nonzero class. Tensor homotopies are the native bifunctor
totalization homotopies, and homology uses native stability of isomorphisms under retracts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

private theorem quasiIso_of_homotopyArrowRetract
    {K K' L L' : Complex R} (f : K ⟶ K') (g : L ⟶ L') [QuasiIso g]
    (i : K ⟶ L) (i' : K' ⟶ L') (r : L ⟶ K) (r' : L' ⟶ K')
    (hi : i ≫ g = f ≫ i') (hr : r ≫ f = g ≫ r')
    (h : Homotopy (i ≫ r) (𝟙 K)) (h' : Homotopy (i' ≫ r') (𝟙 K')) : QuasiIso f := by
  constructor
  intro n
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
  let a : RetractArrow (HomologicalComplex.homologyMap f n)
      (HomologicalComplex.homologyMap g n) :=
    { i := Arrow.homMk (HomologicalComplex.homologyMap i n)
        (HomologicalComplex.homologyMap i' n) (by
          simpa only [HomologicalComplex.homologyMap_comp] using
            congrArg (fun t => HomologicalComplex.homologyMap t n) hi)
      r := Arrow.homMk (HomologicalComplex.homologyMap r n)
        (HomologicalComplex.homologyMap r' n) (by
          simpa only [HomologicalComplex.homologyMap_comp] using
            congrArg (fun t => HomologicalComplex.homologyMap t n) hr)
      retract := by
        apply Arrow.hom_ext
        · change HomologicalComplex.homologyMap i n ≫
            HomologicalComplex.homologyMap r n = 𝟙 _
          rw [← HomologicalComplex.homologyMap_comp, h.homologyMap_eq,
            HomologicalComplex.homologyMap_id]
        · change HomologicalComplex.homologyMap i' n ≫
            HomologicalComplex.homologyMap r' n = 𝟙 _
          rw [← HomologicalComplex.homologyMap_comp, h'.homologyMap_eq,
            HomologicalComplex.homologyMap_id] }
  exact (MorphismProperty.isomorphisms (ModuleCat.{u} R)).of_retract a
    (inferInstanceAs (IsIso (HomologicalComplex.homologyMap g n)))

/-- A homotopy retract of an actual K-flat complex is K-flat. Both retraction equations
are obtained by tensoring the supplied homotopy, not by assuming a tensor result. -/
theorem isKFlat_of_homotopyRetract {K L : Complex R} [IsKFlat L]
    (i : K ⟶ L) (r : L ⟶ K) (h : Homotopy (i ≫ r) (𝟙 K)) : IsKFlat K where
  tensorLeft {X Y} f hf := by
    letI : QuasiIso f := hf
    have hx : Homotopy ((i ▷ X) ≫ (r ▷ X)) (𝟙 (K ⊗ X)) := by
      have hh := HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 X)
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
      change Homotopy ((i ≫ r) ▷ X) ((𝟙 K) ▷ X) at hh
      simpa only [comp_whiskerRight, id_whiskerRight] using hh
    have hy : Homotopy ((i ▷ Y) ≫ (r ▷ Y)) (𝟙 (K ⊗ Y)) := by
      have hh := HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 Y)
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
      change Homotopy ((i ≫ r) ▷ Y) ((𝟙 K) ▷ Y) at hh
      simpa only [comp_whiskerRight, id_whiskerRight] using hh
    exact quasiIso_of_homotopyArrowRetract (K ◁ f) (L ◁ f)
      (i ▷ X) (i ▷ Y) (r ▷ X) (r ▷ Y)
      (whisker_exchange i f).symm (whisker_exchange r f).symm hx hy
  tensorRight {X Y} f hf := by
    letI : QuasiIso f := hf
    have hx : Homotopy ((X ◁ i) ≫ (X ◁ r)) (𝟙 (X ⊗ K)) := by
      have hh := HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) h
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
      change Homotopy (X ◁ (i ≫ r)) (X ◁ 𝟙 K) at hh
      simpa only [whiskerLeft_comp, whiskerLeft_id] using hh
    have hy : Homotopy ((Y ◁ i) ≫ (Y ◁ r)) (𝟙 (Y ⊗ K)) := by
      have hh := HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 Y) h
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
      change Homotopy (Y ◁ (i ≫ r)) (Y ◁ 𝟙 K) at hh
      simpa only [whiskerLeft_comp, whiskerLeft_id] using hh
    exact quasiIso_of_homotopyArrowRetract (f ▷ K) (f ▷ L)
      (X ◁ i) (Y ◁ i) (X ◁ r) (Y ◁ r)
      (whisker_exchange f i) (whisker_exchange f r) hx hy

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native K-projective lifting gives an actual section up to homotopy for any actual
quasi-isomorphism onto K. The source of the quasi-isomorphism need not be projective. -/
def kProjectiveSection {K L : Complex R} [K.IsKProjective]
    (q : L ⟶ K) [QuasiIso q] :
    { s : K ⟶ L // Nonempty (Homotopy (s ≫ q) (𝟙 K)) } := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  haveI : IsIso (DerivedCategory.Qh.map (Q.map q)) := by
    apply Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff q).mpr (by infer_instance)
  obtain ⟨sH, hsH⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (Q.obj L)).surjective
    (inv (DerivedCategory.Qh.map (Q.map q)))
  obtain ⟨s, hs⟩ := Q.map_surjective sH
  have hret : Q.map s ≫ Q.map q = 𝟙 (Q.obj K) := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective K (Q.obj K)).injective
    simp only [Functor.map_comp, hs, hsH, IsIso.inv_hom_id, Functor.map_id]
  refine ⟨s, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp, hret, Functor.map_id]

namespace KFlatReplacement

variable (P : KFlatReplacement R)

/-- An actual K-projective complex is a homotopy retract of its actual K-flat replacement,
so it is K-flat. No projectivity of the replacement is required. -/
theorem isKFlat_of_isKProjective (K : Complex R) [K.IsKProjective] : IsKFlat K := by
  obtain ⟨s, hs⟩ := kProjectiveSection (P.augmentation.app K)
  exact isKFlat_of_homotopyRetract s (P.augmentation.app K) hs.some

/-- A bounded-above complex of projective R-modules is K-flat, using native K-projectivity
and the model's actual augmentation and K-flat replacement. -/
theorem isKFlat_of_boundedProjective (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ n, Projective (K.X n)] : IsKFlat K := by
  letI : K.IsKProjective := CochainComplex.isKProjective_of_projective K d
  exact P.isKFlat_of_isKProjective K

/-- Extending an actual nonnegative projective complex by degree negation gives a K-flat
integer cochain complex, with no flatness hypothesis on its augmentation target. -/
theorem isKFlat_extend_projective (K : ChainComplex (ModuleCat.{u} R) ℕ)
    [∀ n, Projective (K.X n)] : IsKFlat (K.extend ComplexShape.embeddingDownNat) :=
  P.isKFlat_of_isKProjective _

end KFlatReplacement

end ModuleCat.DerivedTensor
