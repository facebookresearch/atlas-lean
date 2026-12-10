/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnecting

/-!
# The obstruction from two short exact inverse systems

For `0 → N → U → M → 0`, vanishing of the actual first derived limit
of `N` makes the original map from the first derived limit of `U` to
that of `M` an isomorphism. Exactness and its epimorphism law come
from the native product-difference snake sequence. A second system
`0 → M → V → I → 0` then identifies the original limit cokernel
with the kernel of the original derived map from `U` to `V`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.SequentialObstruction

open SequentialConnecting

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- This is the actual derived image of the original quotient map.
The isomorphism is earned from exactness and vanishing, rather than
included among the data of the two systems. -/
def rightDerivedQuotientIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (hN : IsZero (rightDerivedOne.obj S.X₁)) :
    rightDerivedOne.obj S.X₂ ≅ rightDerivedOne.obj S.X₃ := by
  let A := derivedRow S
  letI : Mono (rightDerivedOne.map S.g) :=
    (A.exact_iff_mono (hN.eq_zero_of_src A.f)).mp (derivedRow_exact S hS)
  letI : Epi (rightDerivedOne.map S.g) := rightDerivedMap_epi S hS
  exact asIso (rightDerivedOne.map S.g)

@[simp]
theorem rightDerivedQuotientIso_hom (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hN : IsZero (rightDerivedOne.obj S.X₁)) :
    (rightDerivedQuotientIso S hS hN).hom = rightDerivedOne.map S.g := rfl

@[reassoc]
theorem rightDerivedQuotientIso_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hN : IsZero (rightDerivedOne.obj S.X₁))
    (hN' : IsZero (rightDerivedOne.obj T.X₁)) :
    rightDerivedOne.map φ.τ₂ ≫ (rightDerivedQuotientIso T hT hN').hom =
      (rightDerivedQuotientIso S hS hN).hom ≫ rightDerivedOne.map φ.τ₃ := by
  simpa only [rightDerivedQuotientIso_hom, ← Functor.map_comp] using
    congrArg (fun f => (rightDerivedOne (C := C)).map f) φ.comm₂₃

@[reassoc]
theorem rightDerivedQuotientIso_inv_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hN : IsZero (rightDerivedOne.obj S.X₁))
    (hN' : IsZero (rightDerivedOne.obj T.X₁)) :
    rightDerivedOne.map φ.τ₃ ≫ (rightDerivedQuotientIso T hT hN').inv =
      (rightDerivedQuotientIso S hS hN).inv ≫ rightDerivedOne.map φ.τ₂ := by
  apply (cancel_epi (rightDerivedQuotientIso S hS hN).hom).mp
  rw [← Category.assoc, ← rightDerivedQuotientIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

def rightDerivedKernelComparison (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hN : IsZero (rightDerivedOne.obj S.X₁))
    {V : ℕᵒᵖ ⥤ C} (i : S.X₃ ⟶ V) :
    kernel (rightDerivedOne.map (S.g ≫ i)) ≅ kernel (rightDerivedOne.map i) :=
  kernel.mapIso _ _ (rightDerivedQuotientIso S hS hN) (Iso.refl _)
    (by simp only [Category.comp_id, rightDerivedQuotientIso_hom, Functor.map_comp])

@[reassoc]
theorem rightDerivedKernelComparison_inv_projection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hN : IsZero (rightDerivedOne.obj S.X₁))
    {V : ℕᵒᵖ ⥤ C} (i : S.X₃ ⟶ V) :
    (rightDerivedKernelComparison S hS hN i).inv ≫
        kernel.ι (rightDerivedOne.map (S.g ≫ i)) =
      kernel.ι (rightDerivedOne.map i) ≫ (rightDerivedQuotientIso S hS hN).inv := by
  simp only [rightDerivedKernelComparison, kernel.mapIso_inv, kernel.map_ι]

def obstructionMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (hN : IsZero (rightDerivedOne.obj S.X₁)) {V I : ℕᵒᵖ ⥤ C}
    (i : S.X₃ ⟶ V) (p : V ⟶ I) (hip : i ≫ p = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact) : limit I ⟶ rightDerivedOne.obj S.X₂ :=
  connecting (ShortComplex.mk i p hip) hT ≫ (rightDerivedQuotientIso S hS hN).inv

def obstructionCokernelIsoKernel (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hN : IsZero (rightDerivedOne.obj S.X₁))
    {V I : ℕᵒᵖ ⥤ C} (i : S.X₃ ⟶ V) (p : V ⟶ I) (hip : i ≫ p = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact) :
    cokernel (limMap p) ≅ kernel (rightDerivedOne.map (S.g ≫ i)) :=
  connectingCokernelIsoKernel (ShortComplex.mk i p hip) hT ≪≫
    (rightDerivedKernelComparison S hS hN i).symm

@[reassoc]
theorem obstructionCokernelIsoKernel_projection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hN : IsZero (rightDerivedOne.obj S.X₁))
    {V I : ℕᵒᵖ ⥤ C} (i : S.X₃ ⟶ V) (p : V ⟶ I) (hip : i ≫ p = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact) :
    cokernel.π (limMap p) ≫ (obstructionCokernelIsoKernel S hS hN i p hip hT).hom ≫
        kernel.ι (rightDerivedOne.map (S.g ≫ i)) = obstructionMap S hS hN i p hip hT := by
  dsimp only [obstructionCokernelIsoKernel, Iso.trans_hom, Iso.symm_hom, obstructionMap]
  rw [Category.assoc, rightDerivedKernelComparison_inv_projection,
    ← Category.assoc, connectingCokernelIsoKernel_projection_assoc]

@[reassoc]
theorem obstructionMap_naturality {S S' : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ S') (hS : S.ShortExact) (hS' : S'.ShortExact)
    (hN : IsZero (rightDerivedOne.obj S.X₁))
    (hN' : IsZero (rightDerivedOne.obj S'.X₁))
    {V I V' I' : ℕᵒᵖ ⥤ C}
    (i : S.X₃ ⟶ V) (p : V ⟶ I) (hip : i ≫ p = 0)
    (i' : S'.X₃ ⟶ V') (p' : V' ⟶ I') (hip' : i' ≫ p' = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact)
    (hT' : (ShortComplex.mk i' p' hip').ShortExact)
    (ψ : ShortComplex.mk i p hip ⟶ ShortComplex.mk i' p' hip')
    (hM : ψ.τ₁ = φ.τ₃) :
    obstructionMap S hS hN i p hip hT ≫ rightDerivedOne.map φ.τ₂ =
      limMap ψ.τ₃ ≫ obstructionMap S' hS' hN' i' p' hip' hT' := by
  dsimp only [obstructionMap]
  rw [Category.assoc, ← rightDerivedQuotientIso_inv_naturality,
    ← hM, ← Category.assoc, connecting_naturality, Category.assoc]

end CategoryTheory.Limits.SequentialObstruction
