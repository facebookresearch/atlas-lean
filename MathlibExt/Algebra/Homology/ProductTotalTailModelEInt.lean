/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModel
public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.CategoryTheory.Functor.IntegerCoconeEIntExtension

/-!
# The actual tail-model comparison at both native interval endpoints

The original negative-cutoff diagram and native prefix-kernel diagram
compare through their earned tail isomorphisms. Both use the same actual
ambient total as their cocone. Extending these diagrams by zero at the
bottom and that same total at the top preserves the comparison, including
all original maps into the total.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {F G : ℤ ⥤ C} (e : F ≅ G) (T : C)
  (ιF : ∀ i, F.obj i ⟶ T) (ιG : ∀ i, G.obj i ⟶ T)
  (hF : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ιF j = ιF i)
  (hG : ∀ {i j : ℤ} (f : i ⟶ j), G.map f ≫ ιG j = ιG i)
  (he : ∀ i, (e.app i).hom ≫ ιG i = ιF i)

include he in
/-- A comparison preserving the same actual cocone extends by the
identity on its zero bottom and original top object. -/
def integerCoconeEIntExtensionIso :
    integerCoconeEIntExtension F T ιF hF ≅ integerCoconeEIntExtension G T ιG hG := by
  refine NatIso.ofComponents (fun i => ?_) ?_
  · induction i using WithBotTop.rec with
    | bot => exact Iso.refl _
    | coe i => exact e.app i
    | top => exact Iso.refl _
  · intro i j f
    have hf := leOfHom f
    induction i using WithBotTop.rec with
    | bot =>
      induction j using WithBotTop.rec <;> simp [integerCoconeEIntExtension]
    | coe i =>
      induction j using WithBotTop.rec with
      | bot => simp at hf
      | coe j =>
        have hij : i ≤ j := by simpa using hf
        change F.map (homOfLE hij) ≫ (e.app j).hom =
          (e.app i).hom ≫ G.map (homOfLE hij)
        exact e.hom.naturality (homOfLE hij)
      | top =>
        change ιF i ≫ 𝟙 T = (e.app i).hom ≫ ιG i
        simpa only [Category.comp_id] using (he i).symm
    | top =>
      induction j using WithBotTop.rec with
      | bot => simp at hf
      | coe j => simp at hf
      | top => simp [integerCoconeEIntExtension]

end CategoryTheory.Functor

namespace HomologicalComplex₂

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The original negative-cutoff indexing, as a functor into decreasing stages. -/
def productTotalNegativeIndexFunctor : ℤ ⥤ OrderDual ℤ where
  obj i := (-i : ℤ)
  map {i j} f := homOfLE (show (-j : ℤ) ≤ -i from by have h := leOfHom f; omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual native prefix-kernel tails in the original increasing index. -/
def productTotalNativeIncreasingTailFunctor : ℤ ⥤ CochainComplex C ℤ :=
  productTotalNegativeIndexFunctor ⋙ productTotalNativeTailFunctor M hneg

/-- The same original total receives each native kernel tail by its original inclusion. -/
def productTotalNativeIncreasingTailInclusion (i : ℤ) :
    (productTotalNativeIncreasingTailFunctor M hneg).obj i ⟶ M.dualResolutionTotal :=
  kernel.ι (productTotalTailPrefixProjection M hneg (-i))

/-- The actual kernel-tail cutoff maps retain the same original cocone. -/
@[reassoc]
theorem productTotalNativeIncreasingTailInclusion_naturality {i j : ℤ} (f : i ⟶ j) :
    (productTotalNativeIncreasingTailFunctor M hneg).map f ≫
        productTotalNativeIncreasingTailInclusion M hneg j =
      productTotalNativeIncreasingTailInclusion M hneg i := by
  have h : -j ≤ -i := by have hf := leOfHom f; omega
  simpa only [productTotalNativeIncreasingTailFunctor, productTotalNegativeIndexFunctor,
    Functor.comp_map, productTotalNativeIncreasingTailInclusion] using
      productTotalNativeTailFunctor_map_ι M hneg (-j) (-i) h

/-- The original finite-tail diagram compares naturally with its actual native kernels. -/
def productTotalIncreasingTailModelIso :
    M.dualResolutionTailFunctor ≅ productTotalNativeIncreasingTailFunctor M hneg :=
  NatIso.ofComponents (fun i => productTotalTailModelIso M hneg (-i)) (fun {i j} f => by
    have h : -j ≤ -i := by have hf := leOfHom f; omega
    simpa only [dualResolutionTailFunctor, productTotalNativeIncreasingTailFunctor,
      productTotalNegativeIndexFunctor, Functor.comp_map] using
        productTotalTailModelIso_naturality M hneg (-j) (-i) h)

/-- The actual native tail diagram retains zero and the same original total at its endpoints. -/
def productTotalNativeEIntTailFunctor : EInt ⥤ CochainComplex C ℤ :=
  Functor.integerCoconeEIntExtension (productTotalNativeIncreasingTailFunctor M hneg)
    M.dualResolutionTotal (productTotalNativeIncreasingTailInclusion M hneg)
    (productTotalNativeIncreasingTailInclusion_naturality M hneg)

/-- The original model comparison retains every original finite interval and both endpoints. -/
def productTotalEIntTailModelIso :
    M.dualResolutionTailEIntFunctor ≅ productTotalNativeEIntTailFunctor M hneg := by
  have hOld : ∀ {i j : ℤ} (f : i ⟶ j),
      M.dualResolutionTailFunctor.map f ≫ M.dualResolutionTailInclusion (-j) =
        M.dualResolutionTailInclusion (-i) := by
    intro i j f
    exact M.dualResolutionTailMap_inclusion (-j) (-i)
      (by have h := leOfHom f; omega)
  change Functor.integerCoconeEIntExtension M.dualResolutionTailFunctor M.dualResolutionTotal
    (fun i => M.dualResolutionTailInclusion (-i)) hOld ≅
      Functor.integerCoconeEIntExtension (productTotalNativeIncreasingTailFunctor M hneg)
        M.dualResolutionTotal (productTotalNativeIncreasingTailInclusion M hneg)
        (productTotalNativeIncreasingTailInclusion_naturality M hneg)
  exact Functor.integerCoconeEIntExtensionIso (productTotalIncreasingTailModelIso M hneg)
    M.dualResolutionTotal (fun i => M.dualResolutionTailInclusion (-i))
    (productTotalNativeIncreasingTailInclusion M hneg) hOld
    (productTotalNativeIncreasingTailInclusion_naturality M hneg)
    (fun i => productTotalTailModelIso_hom_ι M hneg (-i))

/-- The actual extended native tail maps remain monomorphisms at every endpoint. -/
theorem productTotalNativeEIntTailFunctor_map_mono {i j : EInt} (f : i ⟶ j) :
    Mono ((productTotalNativeEIntTailFunctor M hneg).map f) := by
  exact Functor.integerCoconeEIntExtension_map_mono
    (productTotalNativeIncreasingTailFunctor M hneg) M.dualResolutionTotal
    (productTotalNativeIncreasingTailInclusion M hneg)
    (productTotalNativeIncreasingTailInclusion_naturality M hneg)
    (by
      intro i j g
      change Mono ((productTotalNativeTailFunctor M hneg).map
        (productTotalNegativeIndexFunctor.map g))
      infer_instance)
    (by
      intro i
      change Mono (kernel.ι (productTotalTailPrefixProjection M hneg (-i)))
      infer_instance) f

end HomologicalComplex₂
