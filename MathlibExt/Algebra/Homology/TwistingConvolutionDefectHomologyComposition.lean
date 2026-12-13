/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefectHomology
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic

/-!
# Coefficient composition of the native homology defect pairing

Postcomposition by an actual coefficient complex map gives a linear map of
native Hom complexes and hence its original homology map. Native cocycle
classes are natural for this map. Their original kernel/cokernel projection
is additive and surjective.

The existing integer-bilinear defect pairing therefore satisfies the same
coefficient-composition equation as the original cochain defect: the defect
of the second map on the transported inputs plus transport of the first
defect. Coefficient arrows need not be invertible or multiplicative. No
associativity assertion is made for the defect pairing.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomComplex.Cochain MonoidalCategory

universe u v w

namespace CochainComplex

section Linear
variable (P : Type w) [Ring P] {V : Type u} [Category.{v} V] [Preadditive V] [Linear P V]
  {C C' A B E : CochainComplex V ℤ}

/-- The existing source/coefficient transport as a linear map. -/
def linearSourceTargetMap (ψ : C' ⟶ C) (φ : A ⟶ B) (i : ℤ) :
    HomComplex.Cochain C A i →ₗ[P] HomComplex.Cochain C' B i where
  toFun := sourceTargetMap ψ φ
  map_add' := (sourceTargetMap ψ φ).map_add
  map_smul' := by
    intro r z
    simp only [sourceTargetMap_apply, HomComplex.Cochain.smul_comp,
      HomComplex.Cochain.comp_smul]

/-- The actual coefficient map of native linear Hom complexes. -/
def linearHomComplexCoefficientMap (φ : A ⟶ B) :
    linearHomComplex P C A ⟶ linearHomComplex P C B where
  f i := ModuleCat.ofHom (linearSourceTargetMap P (𝟙 C) φ i)
  comm' := by
    intro i j hij
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    exact (sourceTargetMap_δ (𝟙 C) φ z j).symm

@[simp]
theorem linearHomComplexCoefficientMap_f_apply (φ : A ⟶ B) (i : ℤ)
    (z : HomComplex.Cochain C A i) :
    (linearHomComplexCoefficientMap P φ).f i z =
      z.comp (HomComplex.Cochain.ofHom φ) (add_zero i) := by
  simp only [linearHomComplexCoefficientMap, linearSourceTargetMap,
    sourceTargetMap_apply, HomComplex.Cochain.id_comp]

@[simp]
theorem linearHomComplexCoefficientMap_id :
    linearHomComplexCoefficientMap (C := C) P (𝟙 A) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change sourceTargetMap (𝟙 C) (𝟙 A) z = z
  simp only [sourceTargetMap_id, AddMonoidHom.id_apply]

theorem linearHomComplexCoefficientMap_comp (φ : A ⟶ B) (ψ : B ⟶ E) :
    linearHomComplexCoefficientMap (C := C) P φ ≫ linearHomComplexCoefficientMap P ψ =
      linearHomComplexCoefficientMap P (φ ≫ ψ) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change sourceTargetMap (𝟙 C) ψ (sourceTargetMap (𝟙 C) φ z) =
    sourceTargetMap (𝟙 C) (φ ≫ ψ) z
  simpa only [AddMonoidHom.comp_apply, Category.id_comp] using
    congrArg (fun F : HomComplex.Cochain C A i →+ HomComplex.Cochain C E i => F z)
      (sourceTargetMap_comp (𝟙 C) φ (𝟙 C) ψ)

/-- The original native homology map of coefficient postcomposition. -/
def homComplexCoefficientHomologyMap (φ : A ⟶ B) (i : ℤ) :
    (linearHomComplex P C A).homology i ⟶ (linearHomComplex P C B).homology i :=
  HomologicalComplex.homologyMap (linearHomComplexCoefficientMap P φ) i

@[simp]
theorem homComplexCoefficientHomologyMap_id (i : ℤ) :
    homComplexCoefficientHomologyMap (C := C) P (𝟙 A) i = 𝟙 _ := by
  simp only [homComplexCoefficientHomologyMap, linearHomComplexCoefficientMap_id,
    HomologicalComplex.homologyMap_id]

theorem homComplexCoefficientHomologyMap_comp (φ : A ⟶ B) (ψ : B ⟶ E) (i : ℤ) :
    homComplexCoefficientHomologyMap (C := C) P (φ ≫ ψ) i =
      homComplexCoefficientHomologyMap P φ i ≫ homComplexCoefficientHomologyMap P ψ i := by
  simp only [homComplexCoefficientHomologyMap, ← linearHomComplexCoefficientMap_comp,
    HomologicalComplex.homologyMap_comp]

private abbrev sci (X : CochainComplex V ℤ) (i : ℤ) :=
  (linearHomComplex P C X).homologyIsoSc' (i - 1) i (i + 1)
    (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i)
private abbrev scm (φ : A ⟶ B) (i : ℤ) :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat P) (.up ℤ) (i - 1) i (i + 1)).map
    (linearHomComplexCoefficientMap (C := C) P φ)

private theorem coefficient_homology_sc (φ : A ⟶ B) (i : ℤ) :
    homComplexCoefficientHomologyMap (C := C) P φ i =
      (sci P A i).hom ≫ ShortComplex.homologyMap (scm P φ i) ≫ (sci P B i).inv := by
  have h := congrArg (fun f : (linearHomComplex P C A).sc i ⟶
      (linearHomComplex P C B).sc' (i - 1) i (i + 1) => ShortComplex.homologyMap f)
    ((HomologicalComplex.natIsoSc' (ModuleCat P) (.up ℤ) (i - 1) i (i + 1)
      (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i)).hom.naturality
        (linearHomComplexCoefficientMap (C := C) P φ))
  simp only [ShortComplex.homologyMap_comp] at h
  change homComplexCoefficientHomologyMap P φ i ≫ (sci P B i).hom =
    (sci P A i).hom ≫ ShortComplex.homologyMap (scm P φ i) at h
  apply (cancel_mono (sci P B i).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

end Linear

section Modules
variable {R : Type u} [CommRing R] {C A B E : CochainComplex (ModuleCat.{v} R) ℤ}
private abbrev sc (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (linearHomComplex ℤ C X).sc' (i - 1) i (i + 1)
private abbrev q (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (sc (C := C) X i).moduleCatLeftHomologyData
private abbrev modelIso (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  sci (C := C) ℤ X i ≪≫ (q X i).homologyIso
private def cycleToModel (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    HomComplex.Cocycle C X i →ₗ[ℤ] (q (C := C) X i).K where
  toFun f := ⟨f.1, f.2⟩
  map_add' := by intros; apply Subtype.ext; rfl
  map_smul' := by intros; apply Subtype.ext; rfl

/-- The original native cocycle class projection as an integer-linear map. -/
def homComplexClassLinear (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    HomComplex.Cocycle C X i →ₗ[ℤ] (linearHomComplex ℤ C X).homology i := by
  exact (modelIso X i).inv.hom.comp ((q X i).π.hom.comp (cycleToModel X i))

@[simp]
theorem homComplexClassLinear_apply (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (f : HomComplex.Cocycle C X i) : homComplexClassLinear X i f = homComplexClass f := rfl

/-- The original native class projection preserves addition. -/
theorem homComplexClass_add {X : CochainComplex (ModuleCat.{v} R) ℤ} {i : ℤ}
    (f g : HomComplex.Cocycle C X i) :
    homComplexClass (f + g) = homComplexClass f + homComplexClass g := by
  simpa only [homComplexClassLinear_apply] using (homComplexClassLinear X i).map_add f g

/-- Every native Hom-complex homology class has a genuine native cocycle representative. -/
theorem homComplexClass_surjective (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    Function.Surjective (homComplexClass (C := C) (X := X) (i := i)) := by
  intro x
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (q (C := C) X i).π).mp inferInstance
    ((modelIso X i).hom x)
  refine ⟨⟨z.1, z.2⟩, ?_⟩
  change (modelIso X i).inv ((q X i).π z) = x
  rw [hz]
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
    ConcreteCategory.congr_hom (modelIso (C := C) X i).hom_inv_id x

/-- Original native cocycle classes are natural for actual coefficient homology maps. -/
theorem homComplexCoefficientHomologyMap_class (φ : A ⟶ B) {i : ℤ}
    (f : HomComplex.Cocycle C A i) :
    homComplexCoefficientHomologyMap ℤ φ i (homComplexClass f) =
      homComplexClass (f.postcomp φ) := by
  let za : (q (C := C) A i).K := ⟨f.1, f.2⟩
  let zb : (q (C := C) B i).K := ⟨(f.postcomp φ).1, (f.postcomp φ).2⟩
  have hk : ShortComplex.cyclesMap' (scm ℤ φ i) (q A i) (q B i) za = zb := by
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap'_i (scm ℤ φ i) (q A i) (q B i)) za
    change (ShortComplex.cyclesMap' (scm ℤ φ i) (q A i) (q B i) za).1 =
      (linearHomComplexCoefficientMap ℤ φ).f i f.1 at h
    simpa only [linearHomComplexCoefficientMap_f_apply] using h
  have hn := ConcreteCategory.congr_hom
    (ShortComplex.LeftHomologyData.leftHomologyIso_inv_naturality
      (scm ℤ φ i) (q A i) (q B i)) ((q A i).π za)
  have hp := ConcreteCategory.congr_hom
    (ShortComplex.leftHomologyπ_naturality' (scm ℤ φ i) (q A i) (q B i)) za
  simp only [ModuleCat.comp_apply] at hn hp
  rw [hp, hk] at hn
  rw [coefficient_homology_sc]
  change (sci ℤ B i).inv (ShortComplex.homologyMap (scm ℤ φ i)
    ((sci ℤ A i).hom ((sci ℤ A i).inv ((q A i).homologyIso.inv ((q A i).π za))))) =
      (sci ℤ B i).inv ((q B i).homologyIso.inv ((q B i).π zb))
  have hc (x : (sc (C := C) A i).homology) :
      (sci ℤ A i).hom ((sci ℤ A i).inv x) = x := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom (sci (C := C) ℤ A i).inv_hom_id x
  rw [hc, hn]

variable [∀ (X Y : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat.{v} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{v} R))
    ((curriedTensor (ModuleCat.{v} R)).obj X)]
  [∀ (X : ModuleCat.{v} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{v} R))
    ((curriedTensor (ModuleCat.{v} R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat.{v} R)),
    GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [ComonObj C] [MonObj A] [MonObj B] [MonObj E]

private def defectCocycle (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cocycle C A m) (g : HomComplex.Cocycle C A n) :
    HomComplex.Cocycle C B (m + n) := by
  exact HomComplex.Cocycle.mk (coefficientConvolutionDefect φ f.1 g.1) (m + n + 1) rfl
    (coefficientConvolutionDefect_closed φ f.1 g.1 f.2 g.2)

private theorem defectCocycle_comp (φ : A ⟶ B) (ψ : B ⟶ E) {m n : ℤ}
    (f : HomComplex.Cocycle C A m) (g : HomComplex.Cocycle C A n) :
    defectCocycle (φ ≫ ψ) f g =
      defectCocycle ψ (f.postcomp φ) (g.postcomp φ) + (defectCocycle φ f g).postcomp ψ := by
  apply HomComplex.Cocycle.ext
  simpa only [defectCocycle, HomComplex.Cocycle.mk, HomComplex.Cocycle.coe_add,
    HomComplex.Cocycle.postcomp,
    sourceTargetMap_apply, HomComplex.Cochain.id_comp] using
      coefficientConvolutionDefect_comp φ ψ f.1 g.1

/-- Coefficient composition of the actual native graded homology defect pairing. -/
theorem coefficientConvolutionDefectHomology_comp (φ : A ⟶ B) (ψ : B ⟶ E) (m n : ℤ)
    (x : (linearHomComplex ℤ C A).homology m) (y : (linearHomComplex ℤ C A).homology n) :
    coefficientConvolutionDefectHomology (φ ≫ ψ) m n x y =
      coefficientConvolutionDefectHomology ψ m n
        (homComplexCoefficientHomologyMap ℤ φ m x) (homComplexCoefficientHomologyMap ℤ φ n y) +
          homComplexCoefficientHomologyMap ℤ ψ (m + n)
            (coefficientConvolutionDefectHomology φ m n x y) := by
  obtain ⟨f, rfl⟩ := homComplexClass_surjective A m x
  obtain ⟨g, rfl⟩ := homComplexClass_surjective A n y
  simpa only [coefficientConvolutionDefectHomology_apply,
    homComplexCoefficientHomologyMap_class, homComplexClass_add, defectCocycle] using
      congrArg homComplexClass (defectCocycle_comp φ ψ f g)

end Modules
end CochainComplex
