/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPersistentLayer
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOnePreservation
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exact coefficient functors and persistent quotient classes

An additive functor preserving finite limits, finite colimits and countable
products carries a short exact sequence of inverse towers to a short exact
sequence. The canonical limit, product and lim¹ comparisons preserve its
Roos connecting map.

Consequently the cokernel of the compatible-lift map and the kernel of the
lim¹ restriction are identified by the same persistent-class isomorphism
before and after applying the coefficient functor. Both the original
quotient projection and the connecting map are retained in this square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Limits.SequentialPersistentLayer

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D]
  (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) H]

local instance : HasLimitsOfShape ℕᵒᵖ C where
  has_limit T := hasLimit_of_equalizer_and_product T

local instance : HasLimitsOfShape ℕᵒᵖ D where
  has_limit T := hasLimit_of_equalizer_and_product T

local instance : PreservesLimitsOfShape ℕᵒᵖ H :=
  preservesLimit_of_preservesEqualizers_and_product H

/-- Finite exactness applies levelwise to the original short exact tower sequence. -/
theorem coefficientShortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (S.map ((whiskeringRight ℕᵒᵖ C D).obj H)).ShortExact := by
  let W := (whiskeringRight ℕᵒᵖ C D).obj H
  letI : W.Additive where
    map_add := by
      intro T U f g
      ext n
      change H.map (f.app n + g.app n) = H.map (f.app n) + H.map (g.app n)
      exact H.map_add
  letI : PreservesFiniteLimits W := ⟨fun J _ _ => inferInstance⟩
  letI : PreservesFiniteColimits W := ⟨fun J _ _ => inferInstance⟩
  exact hS.map_of_exact W

/-- The native limit comparison respects the inclusion into the tower product. -/
@[reassoc]
theorem preservesLimitIso_toProduct (T : ℕᵒᵖ ⥤ C) :
    (preservesLimitIso H T).hom ≫ sequentialLimitToProduct (T ⋙ H) =
      H.map (sequentialLimitToProduct T) ≫ piComparison H (fun n : ℕ => T.obj (op n)) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialLimitToProduct_π, preservesLimitIso_hom_π,
    piComparison_comp_π, ← H.map_comp]

/-- Finite exactness and the lim¹ comparison identify the native restriction kernels. -/
def restrictionKernelPreservedIso {T U : ℕᵒᵖ ⥤ C} (η : T ⟶ U) :
    H.obj (kernel (sequentialLimOneMap η)) ≅
      kernel (sequentialLimOneMap (whiskerRight η H)) :=
  PreservesKernel.iso H (sequentialLimOneMap η) ≪≫
    kernel.mapIso (H.map (sequentialLimOneMap η))
      (sequentialLimOneMap (whiskerRight η H))
      (sequentialLimOnePreservedIso H T) (sequentialLimOnePreservedIso H U)
      (sequentialLimOnePreservedIso_naturality H η)

/-- The restriction-kernel comparison retains the original inclusion into lim¹. -/
@[reassoc]
theorem restrictionKernelPreservedIso_ι {T U : ℕᵒᵖ ⥤ C} (η : T ⟶ U) :
    (restrictionKernelPreservedIso H η).hom ≫
        kernel.ι (sequentialLimOneMap (whiskerRight η H)) =
      H.map (kernel.ι (sequentialLimOneMap η)) ≫
        (sequentialLimOnePreservedIso H T).hom := by
  dsimp only [restrictionKernelPreservedIso, Iso.trans_hom, kernel.mapIso, kernel.map]
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- The preserved cokernel of compatible lifts is the native cokernel for the image towers. -/
def traceCokernelPreservedIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    H.obj (cokernel (limMap S.g)) ≅
      cokernel (limMap (whiskerRight S.g H)) :=
  PreservesCokernel.iso H (limMap S.g) ≪≫
    cokernel.mapIso (H.map (limMap S.g)) (limMap (whiskerRight S.g H))
      (preservesLimitIso H S.X₂) (preservesLimitIso H S.X₃)
      ((preservesLimitNatIso H).hom.naturality S.g)

/-- The comparison uses the original quotient projection and the native limit comparison. -/
@[reassoc]
theorem traceCokernelPreservedIso_π (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    H.map (cokernel.π (limMap S.g)) ≫ (traceCokernelPreservedIso H S).hom =
      (preservesLimitIso H S.X₃).hom ≫ cokernel.π (limMap (whiskerRight S.g H)) := by
  change H.map (cokernel.π (limMap S.g)) ≫
      ((PreservesCokernel.iso H (limMap S.g)).hom ≫
        cokernel.map (H.map (limMap S.g)) (limMap (whiskerRight S.g H))
          (preservesLimitIso H S.X₂).hom (preservesLimitIso H S.X₃).hom _) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

/-- The connecting map is preserved by the canonical limit and lim¹ comparisons. -/
@[reassoc]
theorem connecting_preserved (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    H.map (connecting S hS) ≫ (sequentialLimOnePreservedIso H S.X₁).hom =
      (preservesLimitIso H S.X₃).hom ≫
        connecting (S.map ((whiskeringRight ℕᵒᵖ C D).obj H))
          (coefficientShortExact H S hS) := by
  let T := S.map ((whiskeringRight ℕᵒᵖ C D).obj H)
  let hT : T.ShortExact := coefficientShortExact H S hS
  let hR := productRow_shortExact S hS
  letI : Mono (sequentialProductMap S.f) := hR.mono_f
  letI : Epi (sequentialProductMap S.g) := hR.epi_g
  let P := pullback (sequentialProductMap S.g) (sequentialLimitToProduct S.X₃)
  let z : P ⟶ limit S.X₃ := pullback.snd _ _
  let b : P ⟶ sequentialProduct S.X₂ := pullback.fst _ _
  have hb : b ≫ sequentialProductMap S.g = z ≫ sequentialLimitToProduct S.X₃ :=
    pullback.condition
  have hk : (b ≫ sequentialDifference S.X₂) ≫ sequentialProductMap S.g = 0 := by
    rw [Category.assoc, ← sequentialDifference_naturality S.g,
      ← Category.assoc, hb, Category.assoc,
      sequentialLimitToProduct_comp_difference, comp_zero]
  let a : P ⟶ sequentialProduct S.X₁ := hR.exact.lift (b ≫ sequentialDifference S.X₂) hk
  have ha : a ≫ sequentialProductMap S.f = b ≫ sequentialDifference S.X₂ :=
    hR.exact.lift_f _ _
  have hδ := connecting_eq S hS z b a hb ha
  let zH : H.obj P ⟶ limit T.X₃ := H.map z ≫ (preservesLimitIso H S.X₃).hom
  let bH : H.obj P ⟶ sequentialProduct T.X₂ :=
    H.map b ≫ piComparison H (fun n : ℕ => S.X₂.obj (op n))
  let aH : H.obj P ⟶ sequentialProduct T.X₁ :=
    H.map a ≫ piComparison H (fun n : ℕ => S.X₁.obj (op n))
  have hbH : bH ≫ sequentialProductMap T.g = zH ≫ sequentialLimitToProduct T.X₃ := by
    change (H.map b ≫ piComparison H (fun n : ℕ => S.X₂.obj (op n))) ≫
        sequentialProductMap (whiskerRight S.g H) =
      (H.map z ≫ (preservesLimitIso H S.X₃).hom) ≫ sequentialLimitToProduct (S.X₃ ⋙ H)
    rw [Category.assoc, ← piComparison_sequentialProductMap, ← Category.assoc,
      ← H.map_comp, hb, H.map_comp, Category.assoc,
      ← preservesLimitIso_toProduct, ← Category.assoc]
  have haH : aH ≫ sequentialProductMap T.f = bH ≫ sequentialDifference T.X₂ := by
    change (H.map a ≫ piComparison H (fun n : ℕ => S.X₁.obj (op n))) ≫
        sequentialProductMap (whiskerRight S.f H) =
      (H.map b ≫ piComparison H (fun n : ℕ => S.X₂.obj (op n))) ≫
        sequentialDifference (S.X₂ ⋙ H)
    rw [Category.assoc, ← piComparison_sequentialProductMap, ← Category.assoc,
      ← H.map_comp, ha, H.map_comp, Category.assoc,
      map_sequentialDifference_piComparison, ← Category.assoc]
  have hδH := connecting_eq T hT zH bH aH hbH haH
  letI : Epi z := inferInstance
  letI : Epi (H.map z) := inferInstance
  apply (cancel_epi (H.map z)).1
  calc
    H.map z ≫ (H.map (connecting S hS) ≫
        (sequentialLimOnePreservedIso H S.X₁).hom) =
      H.map (a ≫ sequentialLimOneπ S.X₁) ≫ (sequentialLimOnePreservedIso H S.X₁).hom := by
        rw [← Category.assoc, ← H.map_comp, hδ]
    _ = aH ≫ sequentialLimOneπ T.X₁ := by
        rw [H.map_comp, Category.assoc, sequentialLimOnePreservedIso_π, ← Category.assoc]
    _ = H.map z ≫ ((preservesLimitIso H S.X₃).hom ≫ connecting T hT) := by
        simpa only [zH, Category.assoc] using hδH.symm

/-- The persistent-class map is preserved with its original lim¹ kernel inclusion. -/
@[reassoc]
theorem persistentClassMap_preserved (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    H.map (persistentClassMap S hS) ≫ (restrictionKernelPreservedIso H S.f).hom =
      (preservesLimitIso H S.X₃).hom ≫
        persistentClassMap (S.map ((whiskeringRight ℕᵒᵖ C D).obj H))
          (coefficientShortExact H S hS) := by
  apply (cancel_mono (kernel.ι (sequentialLimOneMap (whiskerRight S.f H)))).1
  rw [Category.assoc, restrictionKernelPreservedIso_ι, ← Category.assoc,
    ← H.map_comp, persistentClassMap_ι, Category.assoc, persistentClassMap_ι]
  exact connecting_preserved H S hS

/-- The original persistent quotient isomorphism commutes with exact coefficient transport. -/
@[reassoc]
theorem persistentQuotientIso_preserved (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    H.map (persistentQuotientIso S hS).hom ≫ (restrictionKernelPreservedIso H S.f).hom =
      (traceCokernelPreservedIso H S).hom ≫
        (persistentQuotientIso (S.map ((whiskeringRight ℕᵒᵖ C D).obj H))
          (coefficientShortExact H S hS)).hom := by
  letI : Epi (H.map (cokernel.π (limMap S.g))) := inferInstance
  apply (cancel_epi (H.map (cokernel.π (limMap S.g)))).1
  calc
    H.map (cokernel.π (limMap S.g)) ≫
        (H.map (persistentQuotientIso S hS).hom ≫ (restrictionKernelPreservedIso H S.f).hom) =
      H.map (persistentClassMap S hS) ≫ (restrictionKernelPreservedIso H S.f).hom := by
        rw [← Category.assoc, ← H.map_comp, persistentQuotientIso_π]
    _ = (preservesLimitIso H S.X₃).hom ≫
        persistentClassMap (S.map ((whiskeringRight ℕᵒᵖ C D).obj H))
          (coefficientShortExact H S hS) := persistentClassMap_preserved H S hS
    _ = H.map (cokernel.π (limMap S.g)) ≫
        ((traceCokernelPreservedIso H S).hom ≫
          (persistentQuotientIso (S.map ((whiskeringRight ℕᵒᵖ C D).obj H))
            (coefficientShortExact H S hS)).hom) := by
        rw [← Category.assoc, traceCokernelPreservedIso_π, Category.assoc,
          persistentQuotientIso_π]

end CategoryTheory.Limits.SequentialPersistentLayer
