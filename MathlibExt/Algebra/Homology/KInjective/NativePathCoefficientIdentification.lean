/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeCoefficientNaturality
public import MathlibExt.Algebra.Homology.CochainFunctorCoefficientReconstruction
public import MathlibExt.Algebra.Homology.KInjective.AdditivePathComparison
public import MathlibExt.Algebra.Homology.KInjective.AdditivePathCoefficientTransport
public import MathlibExt.Algebra.Homology.KInjective.FunctorialPathAugmentation
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Native path-functor identification of the actual additive coefficient transport

The original additive comparison is natural in the source complex. Its actual coefficient
map equals the native path functor applied to the original coefficient component.
The reconstructed underlying transformation removes any separate coefficient/shift premise.

The general cone rectangles are named source dependencies; their receiving/review gates
are distinct from this path-specific proof. No global K-injectivity or replacement is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

private def pathIdentityConeMap {E : Type uE} [Category.{vE} E] [Preadditive E]
    [HasBinaryBiproducts E] {K L : CochainComplex E ℤ} (f : K ⟶ L) :
    mappingCone (𝟙 K) ⟶ mappingCone (𝟙 L) :=
  mappingCone.map (𝟙 K) (𝟙 L) f f (by simp)

private theorem pathIdentityConeMap_comp {E : Type uE} [Category.{vE} E] [Preadditive E]
    [HasBinaryBiproducts E] {K L M : CochainComplex E ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    pathIdentityConeMap f ≫ pathIdentityConeMap g = pathIdentityConeMap (f ≫ g) := by
  dsimp only [pathIdentityConeMap]
  symm
  apply mappingCone.map_comp

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

private def pathNormalizedIdentityConeIso (F : C ⥤ D) [F.Additive]
    (J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (injectiveModelPath J) ≅
      mappingCone (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj (J⟦(-1 : ℤ)⟧))) := by
  simpa only [Functor.map_id] using
    mappingCone.mapHomologicalComplexIso (𝟙 (J⟦(-1 : ℤ)⟧)) F

private theorem pathComparison_source_naturality (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    (F.mapHomologicalComplex (.up ℤ)).map ((injectiveModelPathFunctor (C := C)).map f) ≫
        (additiveMappedPathIso F J).hom =
      (additiveMappedPathIso F I).hom ≫
        (injectiveModelPathFunctor (C := D)).map ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let eI := pathNormalizedIdentityConeIso F I
  let eJ := pathNormalizedIdentityConeIso F J
  let u := (H.commShiftIso (-1 : ℤ)).app I
  let v := (H.commShiftIso (-1 : ℤ)).app J
  have hcone : H.map (pathIdentityConeMap (f⟦(-1 : ℤ)⟧')) ≫ eJ.hom =
      eI.hom ≫ pathIdentityConeMap (H.map (f⟦(-1 : ℤ)⟧')) := by
    simpa only [Functor.map_id, pathIdentityConeMap] using
      (CochainComplex.NativeConeSquare.coefficient_source_square
        (F := F) (φ := 𝟙 (I⟦(-1 : ℤ)⟧)) (ψ := 𝟙 (J⟦(-1 : ℤ)⟧))
        (a := f⟦(-1 : ℤ)⟧') (b := f⟦(-1 : ℤ)⟧') (h := by simp))
  have hshift : H.map (f⟦(-1 : ℤ)⟧') ≫ v.hom = u.hom ≫ (H.map f)⟦(-1 : ℤ)⟧' :=
    (H.commShiftIso (-1 : ℤ)).hom.naturality f
  change H.map (pathIdentityConeMap (f⟦(-1 : ℤ)⟧')) ≫
      (eJ.hom ≫ pathIdentityConeMap v.hom) =
    (eI.hom ≫ pathIdentityConeMap u.hom) ≫ pathIdentityConeMap ((H.map f)⟦(-1 : ℤ)⟧')
  calc
    H.map (pathIdentityConeMap (f⟦(-1 : ℤ)⟧')) ≫ (eJ.hom ≫ pathIdentityConeMap v.hom) =
        (H.map (pathIdentityConeMap (f⟦(-1 : ℤ)⟧')) ≫ eJ.hom) ≫ pathIdentityConeMap v.hom :=
      (Category.assoc _ _ _).symm
    _ = (eI.hom ≫ pathIdentityConeMap (H.map (f⟦(-1 : ℤ)⟧'))) ≫ pathIdentityConeMap v.hom :=
      congrArg (fun t => t ≫ pathIdentityConeMap v.hom) hcone
    _ = eI.hom ≫ (pathIdentityConeMap (H.map (f⟦(-1 : ℤ)⟧')) ≫ pathIdentityConeMap v.hom) :=
      Category.assoc _ _ _
    _ = eI.hom ≫ pathIdentityConeMap (H.map (f⟦(-1 : ℤ)⟧') ≫ v.hom) :=
      congrArg (fun t => eI.hom ≫ t) (pathIdentityConeMap_comp _ _)
    _ = eI.hom ≫ pathIdentityConeMap (u.hom ≫ (H.map f)⟦(-1 : ℤ)⟧') :=
      congrArg (fun t => eI.hom ≫ pathIdentityConeMap t) hshift
    _ = eI.hom ≫ (pathIdentityConeMap u.hom ≫ pathIdentityConeMap ((H.map f)⟦(-1 : ℤ)⟧')) :=
      (congrArg (fun t => eI.hom ≫ t) (pathIdentityConeMap_comp _ _)).symm
    _ = (eI.hom ≫ pathIdentityConeMap u.hom) ≫ pathIdentityConeMap ((H.map f)⟦(-1 : ℤ)⟧') :=
      (Category.assoc _ _ _).symm

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts and
`F : C ⥤ D` additive. The actual original path comparison assembles into the genuine
natural isomorphism
\(P_C\,;\,H_F\cong H_F\,;\,P_D\),
where the semicolon means first the left functor, then the right. Its component at an
arbitrary unbounded complex `J` is the constructed `additiveMappedPathIso F J`.

Source: constructed here from native cone-square and shift naturality. -/
def additiveMappedPathFunctorIso (F : C ⥤ D) [F.Additive] :
    injectiveModelPathFunctor (C := C) ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ injectiveModelPathFunctor (C := D) :=
  NatIso.ofComponents (fun J => additiveMappedPathIso F J) (by
    intro I J f
    exact pathComparison_source_naturality F f)

private theorem pathCoefficient_shift (F G : C ⥤ D) [F.Additive] [G.Additive]
    (τ : F ⟶ G) (J : CochainComplex C ℤ) (n : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app (J⟦n⟧) ≫
        ((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app J =
      ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app J ≫
        ((τ.mapHomologicalComplex (.up ℤ)).app J)⟦n⟧' := by
  ext i
  change ((τ.mapHomologicalComplex (.up ℤ)).app (J⟦n⟧)).f i ≫
      (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app J).f i =
    (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app J).f i ≫
      (((τ.mapHomologicalComplex (.up ℤ)).app J)⟦n⟧').f i
  simp only [CategoryTheory.Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Category.comp_id, Category.id_comp]
  rfl

private theorem pathComparison_underlying_coefficient (F G : C ⥤ D) [F.Additive] [G.Additive]
    (τ : F ⟶ G) (J : CochainComplex C ℤ) :
    (additiveMappedPathIso F J).hom ≫
        (injectiveModelPathFunctor (C := D)).map ((τ.mapHomologicalComplex (.up ℤ)).app J) =
      (τ.mapHomologicalComplex (.up ℤ)).app (injectiveModelPath J) ≫
        (additiveMappedPathIso G J).hom := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := G.mapHomologicalComplex (.up ℤ)
  let N := τ.mapHomologicalComplex (.up ℤ)
  let eF := pathNormalizedIdentityConeIso F J
  let eG := pathNormalizedIdentityConeIso G J
  let u := (H.commShiftIso (-1 : ℤ)).app J
  let v := (H'.commShiftIso (-1 : ℤ)).app J
  have hcone : N.app (injectiveModelPath J) ≫ eG.hom =
      eF.hom ≫ pathIdentityConeMap (N.app (J⟦(-1 : ℤ)⟧)) := by
    simpa only [Functor.map_id, pathIdentityConeMap] using
      (CochainComplex.NativeConeSquare.coefficient_transformation_square
        (F := F) (G := G) (τ := τ) (φ := 𝟙 (J⟦(-1 : ℤ)⟧)))
  have hshift : N.app (J⟦(-1 : ℤ)⟧) ≫ v.hom = u.hom ≫ (N.app J)⟦(-1 : ℤ)⟧' :=
    pathCoefficient_shift F G τ J (-1)
  change (eF.hom ≫ pathIdentityConeMap u.hom) ≫ pathIdentityConeMap ((N.app J)⟦(-1 : ℤ)⟧') =
    N.app (injectiveModelPath J) ≫ (eG.hom ≫ pathIdentityConeMap v.hom)
  calc
    (eF.hom ≫ pathIdentityConeMap u.hom) ≫ pathIdentityConeMap ((N.app J)⟦(-1 : ℤ)⟧') =
      eF.hom ≫ (pathIdentityConeMap u.hom ≫ pathIdentityConeMap ((N.app J)⟦(-1 : ℤ)⟧')) :=
        Category.assoc _ _ _
    _ = eF.hom ≫ pathIdentityConeMap (u.hom ≫ (N.app J)⟦(-1 : ℤ)⟧') :=
      congrArg (fun t => eF.hom ≫ t) (pathIdentityConeMap_comp _ _)
    _ = eF.hom ≫ pathIdentityConeMap (N.app (J⟦(-1 : ℤ)⟧) ≫ v.hom) :=
      congrArg (fun t => eF.hom ≫ t) hshift.symm
    _ = eF.hom ≫ (pathIdentityConeMap (N.app (J⟦(-1 : ℤ)⟧)) ≫ pathIdentityConeMap v.hom) :=
      (congrArg (fun t => eF.hom ≫ t) (pathIdentityConeMap_comp _ _)).symm
    _ = (eF.hom ≫ pathIdentityConeMap (N.app (J⟦(-1 : ℤ)⟧))) ≫ pathIdentityConeMap v.hom :=
      (Category.assoc _ _ _).symm
    _ = (N.app (injectiveModelPath J) ≫ eG.hom) ≫ pathIdentityConeMap v.hom :=
      (congrArg (fun t => t ≫ pathIdentityConeMap v.hom) hcone).symm
    _ = N.app (injectiveModelPath J) ≫ (eG.hom ≫ pathIdentityConeMap v.hom) :=
      Category.assoc _ _ _

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,G` additive, and `θ : H_F ⟶ H_G` an ACTUAL arbitrary cochain-reader transformation.
For every unbounded complex `J`, the transported coefficient equals the original native
path-functor map:
\(M_\theta(J)=P_D(\theta_J):P_D(H_F(J))\to P_D(H_G(J))\).
The underlying `τ` is reconstructed from `θ` and proved to recover it; no fullness or
shift-compatibility premise, or expected path-map equality, is supplied.

Source: derived here from actual coefficient reconstruction and native cone/shift squares. -/
theorem additivePathCoefficientMap_eq_nativePathMap
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ) :
    additivePathCoefficientMap F G θ J = (injectiveModelPathFunctor (C := D)).map (θ.app J) := by
  let τ := CategoryTheory.NatTrans.cochainCoefficient θ
  have hθ : τ.mapHomologicalComplex (.up ℤ) = θ :=
    CategoryTheory.NatTrans.cochainCoefficient_mapHomologicalComplex θ
  rw [← hθ]
  apply (cancel_epi (additiveMappedPathIso F J).hom).1
  calc
    (additiveMappedPathIso F J).hom ≫ additivePathCoefficientMap F G
        (τ.mapHomologicalComplex (.up ℤ)) J =
      (τ.mapHomologicalComplex (.up ℤ)).app (injectiveModelPath J) ≫
        (additiveMappedPathIso G J).hom := by
      simp [additivePathCoefficientMap, Category.assoc]
    _ = (additiveMappedPathIso F J).hom ≫
        (injectiveModelPathFunctor (C := D)).map ((τ.mapHomologicalComplex (.up ℤ)).app J) :=
      (pathComparison_underlying_coefficient F G τ J).symm

/-- In the preceding independently universe-indexed preadditive/binary-biproduct setting,
for additive `F,G` and any actual `θ : H_F ⟶ H_G`, the original path transports assemble
into a genuine natural transformation
\(H_F\,;\,P_D\longrightarrow H_G\,;\,P_D\).
Its component is exactly the constructed `additivePathCoefficientMap F G θ J`, with
naturality obtained from the native path functor and original `θ.naturality`.

Source: constructed here from actual native path-map identification. -/
def additivePathCoefficientTransformation (F G : C ⥤ D) [F.Additive] [G.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) :
    F.mapHomologicalComplex (.up ℤ) ⋙ injectiveModelPathFunctor (C := D) ⟶
      G.mapHomologicalComplex (.up ℤ) ⋙ injectiveModelPathFunctor (C := D) where
  app J := additivePathCoefficientMap F G θ J
  naturality := by
    intro I J f
    rw [additivePathCoefficientMap_eq_nativePathMap, additivePathCoefficientMap_eq_nativePathMap]
    change (injectiveModelPathFunctor (C := D)).map ((F.mapHomologicalComplex (.up ℤ)).map f) ≫
        (injectiveModelPathFunctor (C := D)).map (θ.app J) =
      (injectiveModelPathFunctor (C := D)).map (θ.app I) ≫
        (injectiveModelPathFunctor (C := D)).map ((G.mapHomologicalComplex (.up ℤ)).map f)
    simp only [← Functor.map_comp]
    exact congrArg (fun a => (injectiveModelPathFunctor (C := D)).map a) (θ.naturality f)

/-- For the same categories, additive readers and actual coefficient `θ`, the constructed
path transformation is the original native right whisker:
\(\mathrm{PathCoeff}(\theta)=\mathrm{whiskerRight}(\theta,P_D)\)
as transformations from `H_F ⋙ P_D` to `H_G ⋙ P_D`. This is equality of the actual maps.

Source: derived here from their original component formulas. -/
theorem additivePathCoefficientTransformation_eq_whiskerRight
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) :
    additivePathCoefficientTransformation F G θ = whiskerRight θ (injectiveModelPathFunctor (C := D)) := by
  ext J
  exact additivePathCoefficientMap_eq_nativePathMap F G θ J

end CategoryTheory.Functor
