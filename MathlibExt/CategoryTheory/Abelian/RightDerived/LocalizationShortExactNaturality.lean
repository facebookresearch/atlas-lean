/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalization

/-!
# Short exact obstruction sequences of the derived localization unit

The ordinary derived map of an adjunction unit has canonical kernel/coimage and
image/cokernel short exact sequences. Every additive coefficient transformation
induces morphisms of these two sequences, computed by the native kernel and
cokernel maps. Applying any additive right-derived functor to these sequences
gives connecting morphisms natural in that same coefficient transformation.

For an exact reflector with fully faithful right adjoint, the kernel and cokernel
are killed after reflection. The coimage projection and image inclusion therefore
become isomorphisms. The original unit and every map in its two short exact
sequences are retained; faithfulness of the reflector and exactness of the right
adjoint are not required.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD uA vA

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive] (adj : L ⊣ R)

include adj

/-- The ordinary derived coefficient map induced by the original adjunction unit. -/
abbrev rightDerivedLocalizationUnit (F : C ⥤ E) [F.Additive] (n : ℕ) (X : C) :
    (F.rightDerived n).obj X ⟶ ((F ⋙ (L ⋙ R)).rightDerived n).obj X :=
  (NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X

private theorem localization_unit_coefficient_square
    (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) (X : C) :
    adj.rightDerivedLocalizationUnit F n X ≫
        (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X =
      (NatTrans.rightDerived α n).app X ≫ adj.rightDerivedLocalizationUnit F' n X := by
  have h : whiskerLeft F adj.unit ≫ whiskerRight α (L ⋙ R) =
      α ≫ whiskerLeft F' adj.unit := by
    ext Y
    exact (adj.unit.naturality (α.app Y)).symm
  have hd := congrArg (fun β => NatTrans.rightDerived β n) h
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun β => β.app X) hd

/-- The canonical short exact sequence from the kernel to the source and coimage
of the ordinary derived localization unit. -/
def rightDerivedLocalizationKernelSequence (F : C ⥤ E) [F.Additive] (n : ℕ) (X : C) :
    ShortComplex.ShortExactSequences E :=
  ⟨ShortComplex.cokernelSequence (kernel.ι (adj.rightDerivedLocalizationUnit F n X)),
    by exact ShortComplex.shortExact_cokernelSequence _⟩

/-- The canonical short exact sequence from the image to the target and cokernel
of the ordinary derived localization unit. -/
def rightDerivedLocalizationCokernelSequence (F : C ⥤ E) [F.Additive] (n : ℕ) (X : C) :
    ShortComplex.ShortExactSequences E :=
  ⟨ShortComplex.kernelSequence (cokernel.π (adj.rightDerivedLocalizationUnit F n X)),
    by exact ShortComplex.kernelSequence_shortExact _⟩

variable (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F')

/-- The native kernel map induced by an arbitrary additive coefficient transformation. -/
def rightDerivedLocalizationKernelMap (n : ℕ) (X : C) :
    kernel (adj.rightDerivedLocalizationUnit F n X) ⟶
      kernel (adj.rightDerivedLocalizationUnit F' n X) :=
  kernel.map _ _ ((NatTrans.rightDerived α n).app X)
    ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)
    (by exact localization_unit_coefficient_square adj F F' α n X)

/-- The native cokernel map induced by an arbitrary additive coefficient transformation. -/
def rightDerivedLocalizationCokernelMap (n : ℕ) (X : C) :
    cokernel (adj.rightDerivedLocalizationUnit F n X) ⟶
      cokernel (adj.rightDerivedLocalizationUnit F' n X) :=
  cokernel.map _ _ ((NatTrans.rightDerived α n).app X)
    ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)
    (by exact localization_unit_coefficient_square adj F F' α n X)

private theorem localizationKernelMap_ι (n : ℕ) (X : C) :
    adj.rightDerivedLocalizationKernelMap F F' α n X ≫
        kernel.ι (adj.rightDerivedLocalizationUnit F' n X) =
      kernel.ι (adj.rightDerivedLocalizationUnit F n X) ≫
        (NatTrans.rightDerived α n).app X := by
  dsimp only [rightDerivedLocalizationKernelMap, kernel.map]
  exact kernel.lift_ι (adj.rightDerivedLocalizationUnit F' n X)
    (kernel.ι (adj.rightDerivedLocalizationUnit F n X) ≫ (NatTrans.rightDerived α n).app X)
    (by rw [Category.assoc, ← localization_unit_coefficient_square adj F F' α n X,
      ← Category.assoc, kernel.condition, zero_comp])

private theorem localizationCokernelMap_π (n : ℕ) (X : C) :
    cokernel.π (adj.rightDerivedLocalizationUnit F n X) ≫
        adj.rightDerivedLocalizationCokernelMap F F' α n X =
      (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X ≫
        cokernel.π (adj.rightDerivedLocalizationUnit F' n X) := by
  dsimp only [rightDerivedLocalizationCokernelMap, cokernel.map]
  exact cokernel.π_desc (adj.rightDerivedLocalizationUnit F n X)
    ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X ≫
      cokernel.π (adj.rightDerivedLocalizationUnit F' n X))
    (by rw [← Category.assoc, localization_unit_coefficient_square adj F F' α n X,
      Category.assoc, cokernel.condition, comp_zero])

/-- The coefficient map on the abelian coimage of the derived localization unit. -/
def rightDerivedLocalizationCoimageMap (n : ℕ) (X : C) :
    Abelian.coimage (adj.rightDerivedLocalizationUnit F n X) ⟶
      Abelian.coimage (adj.rightDerivedLocalizationUnit F' n X) :=
  cokernel.map _ _ (adj.rightDerivedLocalizationKernelMap F F' α n X)
    ((NatTrans.rightDerived α n).app X)
    (by simp [rightDerivedLocalizationKernelMap, kernel.map])

/-- The coefficient map on the abelian image of the derived localization unit. -/
def rightDerivedLocalizationImageMap (n : ℕ) (X : C) :
    Abelian.image (adj.rightDerivedLocalizationUnit F n X) ⟶
      Abelian.image (adj.rightDerivedLocalizationUnit F' n X) :=
  kernel.map _ _ ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)
    (adj.rightDerivedLocalizationCokernelMap F F' α n X)
    (by simp [rightDerivedLocalizationCokernelMap, cokernel.map])

/-- Every coefficient transformation induces a morphism of the canonical
kernel/coimage short exact sequences, with the original derived middle map. -/
def rightDerivedLocalizationKernelSequenceMap (n : ℕ) (X : C) :
    adj.rightDerivedLocalizationKernelSequence F n X ⟶
      adj.rightDerivedLocalizationKernelSequence F' n X :=
  ObjectProperty.homMk (ShortComplex.homMk
    (adj.rightDerivedLocalizationKernelMap F F' α n X)
    ((NatTrans.rightDerived α n).app X)
    (adj.rightDerivedLocalizationCoimageMap F F' α n X)
    (by
      change adj.rightDerivedLocalizationKernelMap F F' α n X ≫
          kernel.ι (adj.rightDerivedLocalizationUnit F' n X) =
        kernel.ι (adj.rightDerivedLocalizationUnit F n X) ≫
          (NatTrans.rightDerived α n).app X
      exact localizationKernelMap_ι adj F F' α n X)
    (by
      change (NatTrans.rightDerived α n).app X ≫
          cokernel.π (kernel.ι (adj.rightDerivedLocalizationUnit F' n X)) =
        cokernel.π (kernel.ι (adj.rightDerivedLocalizationUnit F n X)) ≫
          adj.rightDerivedLocalizationCoimageMap F F' α n X
      dsimp only [rightDerivedLocalizationCoimageMap, cokernel.map]
      exact (cokernel.π_desc (kernel.ι (adj.rightDerivedLocalizationUnit F n X))
        ((NatTrans.rightDerived α n).app X ≫
          cokernel.π (kernel.ι (adj.rightDerivedLocalizationUnit F' n X)))
        (by rw [← Category.assoc, ← localizationKernelMap_ι adj F F' α n X,
          Category.assoc, cokernel.condition, comp_zero])).symm))

/-- Every coefficient transformation induces a morphism of the canonical
image/cokernel short exact sequences, with the original derived target map. -/
def rightDerivedLocalizationCokernelSequenceMap (n : ℕ) (X : C) :
    adj.rightDerivedLocalizationCokernelSequence F n X ⟶
      adj.rightDerivedLocalizationCokernelSequence F' n X :=
  ObjectProperty.homMk (ShortComplex.homMk
    (adj.rightDerivedLocalizationImageMap F F' α n X)
    ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)
    (adj.rightDerivedLocalizationCokernelMap F F' α n X)
    (by
      change adj.rightDerivedLocalizationImageMap F F' α n X ≫
          kernel.ι (cokernel.π (adj.rightDerivedLocalizationUnit F' n X)) =
        kernel.ι (cokernel.π (adj.rightDerivedLocalizationUnit F n X)) ≫
          (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X
      dsimp only [rightDerivedLocalizationImageMap, kernel.map]
      exact kernel.lift_ι (cokernel.π (adj.rightDerivedLocalizationUnit F' n X))
        (kernel.ι (cokernel.π (adj.rightDerivedLocalizationUnit F n X)) ≫
          (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)
        (by rw [Category.assoc, ← localizationCokernelMap_π adj F F' α n X,
          ← Category.assoc, kernel.condition, zero_comp]))
    (by
      change (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X ≫
          cokernel.π (adj.rightDerivedLocalizationUnit F' n X) =
        cokernel.π (adj.rightDerivedLocalizationUnit F n X) ≫
          adj.rightDerivedLocalizationCokernelMap F F' α n X
      exact (localizationCokernelMap_π adj F F' α n X).symm))

section Connecting

variable [HasInjectiveResolutions E] {A : Type uA} [Category.{vA} A] [Abelian A]
  (T : E ⥤ A) [T.Additive]

/-- The connecting map of any additive right-derived functor on the canonical
kernel/coimage sequence is natural in an arbitrary coefficient transformation. -/
theorem rightDerivedLocalizationKernelConnecting_naturality (n q : ℕ) (X : C) :
    (T.rightDerived q).map (adj.rightDerivedLocalizationCoimageMap F F' α n X) ≫
        (Functor.rightDerivedConnecting T q).app
          (adj.rightDerivedLocalizationKernelSequence F' n X) =
      (Functor.rightDerivedConnecting T q).app
          (adj.rightDerivedLocalizationKernelSequence F n X) ≫
        (T.rightDerived (q + 1)).map (adj.rightDerivedLocalizationKernelMap F F' α n X) :=
  (Functor.rightDerivedConnecting T q).naturality
    (adj.rightDerivedLocalizationKernelSequenceMap F F' α n X)

/-- The connecting map of any additive right-derived functor on the canonical
image/cokernel sequence is natural in an arbitrary coefficient transformation. -/
theorem rightDerivedLocalizationCokernelConnecting_naturality (n q : ℕ) (X : C) :
    (T.rightDerived q).map (adj.rightDerivedLocalizationCokernelMap F F' α n X) ≫
        (Functor.rightDerivedConnecting T q).app
          (adj.rightDerivedLocalizationCokernelSequence F' n X) =
      (Functor.rightDerivedConnecting T q).app
          (adj.rightDerivedLocalizationCokernelSequence F n X) ≫
        (T.rightDerived (q + 1)).map (adj.rightDerivedLocalizationImageMap F F' α n X) :=
  (Functor.rightDerivedConnecting T q).naturality
    (adj.rightDerivedLocalizationCokernelSequenceMap F F' α n X)

end Connecting

section Reflection

variable [PreservesFiniteLimits L] [R.Full] [R.Faithful]

/-- Under an exact reflective localization, the coimage projection and image
inclusion in the two canonical short exact sequences become isomorphisms. -/
theorem rightDerivedLocalizationSequenceMaps_isIso (n : ℕ) (X : C) :
    IsIso (L.map (cokernel.π (kernel.ι (adj.rightDerivedLocalizationUnit F n X)))) ∧
      IsIso (L.map (kernel.ι (cokernel.π (adj.rightDerivedLocalizationUnit F n X)))) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  have hm : ∀ S : ShortComplex E, S.ShortExact → (S.map L).ShortExact :=
    ((Functor.exact_tfae L).out 3 0).mp
      (⟨inferInstance, inferInstance⟩ : PreservesFiniteLimits L ∧ PreservesFiniteColimits L)
  have hk := hm (adj.rightDerivedLocalizationKernelSequence F n X).obj
    (adj.rightDerivedLocalizationKernelSequence F n X).property
  have hc := hm (adj.rightDerivedLocalizationCokernelSequence F n X).obj
    (adj.rightDerivedLocalizationCokernelSequence F n X).property
  exact ⟨hk.isIso_g_iff.mpr (adj.rightDerived_localization_unit_kernel_isZero F n X),
    hc.isIso_f_iff.mpr (adj.rightDerived_localization_unit_cokernel_isZero F n X)⟩

end Reflection

end CategoryTheory.Adjunction
