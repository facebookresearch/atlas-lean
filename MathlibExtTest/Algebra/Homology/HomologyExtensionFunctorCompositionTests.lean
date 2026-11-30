/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionFunctorComposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Two successive lifts of a nonsplit homology extension

The actual short exact coefficient sequence ℤ --×2→ ℤ → ℤ/2 is placed in degree 0.
Its homology extension has independently constructed quotient and kernel inputs,
with coordinates 2 and 1. Native carrier lifting first to Type 1 and then Type 2 gives
the same full extension comparison as the composite functor. A scalar 3 sequence map
has middle coordinate 6 before and after these two comparisons.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex.ShortExact

namespace HomologyExtensionFunctorCompositionTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev C₁ := ModuleCat.{1} ℤ
private abbrev C₂ := ModuleCat.{2} ℤ
private abbrev c := ComplexShape.up ℤ
private abbrev F : C ⥤ C₁ := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev G : C₁ ⥤ C₂ := ModuleCat.uliftFunctor.{2, 1} ℤ

private def twice : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2
private def quotient : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

private theorem quotient_twice : quotient.comp twice = 0 := by
  apply LinearMap.ext
  intro x
  change ((2 * x : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  change (2 : ZMod 2) * (x : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private abbrev base : ShortComplex C := ShortComplex.moduleCatMk twice quotient quotient_twice
private theorem base_exact : base.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (x : ZMod 2) = 0 at hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
  exact ⟨y, hy.symm⟩

private theorem base_shortExact : base.ShortExact where
  exact := base_exact
  mono_f := (ModuleCat.mono_iff_injective _).2 (by
    change Function.Injective (twice : ℤ → ℤ)
    intro x y h
    change (2 : ℤ) * x = 2 * y at h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (by
    change Function.Surjective (quotient : ℤ → ZMod 2)
    exact ZMod.intCast_surjective)

private theorem base_nonsplit : ¬ ∃ s : base.X₃ ⟶ base.X₂, s ≫ base.g = 𝟙 base.X₃ := by
  rintro ⟨s, hs⟩
  let l : ZMod 2 →ₗ[ℤ] ℤ := s.hom
  have htwo := map_nsmul l 2 (1 : ZMod 2)
  rw [show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero, two_nsmul] at htwo
  have hsone : l (1 : ZMod 2) = 0 := by
    have hz : (2 : ℤ) * l (1 : ZMod 2) = 0 := (two_mul _).trans htwo.symm
    exact (mul_eq_zero.mp hz).resolve_left (by decide)
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hs) (1 : ZMod 2)
  change (l (1 : ZMod 2) : ZMod 2) = 1 at h
  rw [hsone, Int.cast_zero] at h
  exact zero_ne_one h

private abbrev single : C ⥤ CochainComplex C ℤ := HomologicalComplex.single C c 0
private abbrev S := base.map single

private theorem hS : S.ShortExact := base_shortExact.map_of_exact single
private theorem hki : c.Rel (-1) 0 := by decide
private theorem hij : c.Rel 0 1 := by decide
private abbrev E := hS.homologyExtensionSequence (-1) 0 1 hki hij
private abbrev δL := hS.δ (-1) 0 hki
private abbrev δR := hS.δ 0 1 hij
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev N := ModuleCat.of ℤ (ZMod 2)
private abbrev middleIso : E.X₂ ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) Z
private abbrev residueIso : S.X₃.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) N
private abbrev decodeMiddle : E.X₂ ⟶ Z := middleIso.hom
private abbrev decodeLeft : E.X₁ ⟶ Z := E.f ≫ decodeMiddle
private abbrev decodeRight : E.X₃ ⟶ N := kernel.ι δR ≫ residueIso.hom
private def oneClass : E.X₂ := middleIso.inv.hom (1 : ℤ)
private def quotientClass : E.X₁ := (cokernel.π δL).hom oneClass
private def kernelClass : E.X₃ := E.g.hom oneClass

private theorem oneClass_value : decodeMiddle.hom oneClass = (1 : ℤ) :=
  ModuleCat.hom_inv_apply middleIso 1

private theorem left_characteristic :
    cokernel.π δL ≫ decodeLeft = decodeMiddle ≫ ModuleCat.ofHom twice := by
  have h := hS.homologyExtensionSequence_π_f (-1) 0 1 hki hij
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    c (0 : ℤ) (ModuleCat.ofHom twice)
  change cokernel.π δL ≫ (E.f ≫ middleIso.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ middleIso.hom) h).trans hn)

private theorem right_characteristic :
    E.g ≫ decodeRight = decodeMiddle ≫ ModuleCat.ofHom quotient := by
  have h := hS.homologyExtensionSequence_g_ι (-1) 0 1 hki hij
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    c (0 : ℤ) (ModuleCat.ofHom quotient)
  change E.g ≫ (kernel.ι δR ≫ residueIso.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ residueIso.hom) h).trans hn)

private theorem left_value : decodeLeft.hom quotientClass = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_characteristic oneClass
  change decodeLeft.hom quotientClass = twice (decodeMiddle.hom oneClass) at h
  rw [oneClass_value] at h
  exact h

private theorem right_value (x : E.X₂) :
    decodeRight.hom (E.g.hom x) = (decodeMiddle.hom x : ZMod 2) := by
  have h := ConcreteCategory.congr_hom right_characteristic x
  exact h

private theorem kernel_value : decodeRight.hom kernelClass = (1 : ZMod 2) := by
  change decodeRight.hom (E.g.hom oneClass) = _
  rw [right_value, oneClass_value]
  rfl

private theorem kernelClass_two : kernelClass + kernelClass = 0 := by
  have hm : Mono decodeRight := by
    change Mono (kernel.ι δR ≫ residueIso.hom)
    infer_instance
  have hi : Function.Injective decodeRight.hom :=
    (ModuleCat.mono_iff_injective decodeRight).1 hm
  apply hi
  rw [map_add, map_zero, kernel_value]
  rfl

private theorem extension_nonsplit : ¬ ∃ s : E.X₃ ⟶ E.X₂, s ≫ E.g = 𝟙 E.X₃ := by
  rintro ⟨s, hs⟩
  have htwo : (decodeMiddle.hom (s.hom kernelClass) : ℤ) +
      decodeMiddle.hom (s.hom kernelClass) = 0 := by
    have h := congrArg (fun x : E.X₃ => decodeMiddle.hom (s.hom x)) kernelClass_two
    simpa only [map_add, map_zero] using h
  have hzero : decodeMiddle.hom (s.hom kernelClass) = (0 : ℤ) := by
    have hz : (2 : ℤ) * decodeMiddle.hom (s.hom kernelClass) = 0 :=
      (two_mul _).trans htwo
    exact (mul_eq_zero.mp hz).resolve_left (by decide)
  have h := ConcreteCategory.congr_hom hs kernelClass
  change E.g.hom (s.hom kernelClass) = kernelClass at h
  have hv := congrArg decodeRight.hom h
  rw [right_value, hzero, Int.cast_zero, kernel_value] at hv
  exact zero_ne_one hv

private abbrev SF := S.map (F.mapHomologicalComplex c)
private theorem hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
private abbrev SG := SF.map (G.mapHomologicalComplex c)
private theorem hG : SG.ShortExact := hF.map_of_exact (G.mapHomologicalComplex c)
private abbrev EG := hG.homologyExtensionSequence (-1) 0 1 hki hij
private abbrev first := homologyExtensionMapFunctorIso hS F (-1) 0 1 hki hij
private abbrev second := homologyExtensionMapFunctorIso hF G (-1) 0 1 hki hij
private abbrev direct := homologyExtensionMapFunctorIso hS (F ⋙ G) (-1) 0 1 hki hij
private abbrev successive := G.mapShortComplex.map first.hom ≫ second.hom
private abbrev middleFG := (HomologicalComplex.mapHomologyFunctorIso 0 (F ⋙ G)).app S.X₂
private abbrev rightFG := (HomologicalComplex.mapHomologyFunctorIso 0 (F ⋙ G)).app S.X₃

private def finalMiddle : EG.X₂ ⟶ (F ⋙ G).obj Z :=
  middleFG.hom ≫ (F ⋙ G).map decodeMiddle
private def finalLeft : EG.X₁ ⟶ (F ⋙ G).obj Z := EG.f ≫ finalMiddle
private def finalRight : EG.X₃ ⟶ (F ⋙ G).obj N :=
  kernel.ι (hG.δ 0 1 hij) ≫ rightFG.hom ≫ (F ⋙ G).map residueIso.hom

private theorem middle_transport :
    direct.hom.τ₂ ≫ finalMiddle = (F ⋙ G).map decodeMiddle := by
  rw [homologyExtensionMapFunctorIso_hom_τ₂]
  unfold finalMiddle
  change middleFG.inv ≫ (middleFG.hom ≫ (F ⋙ G).map decodeMiddle) =
    (F ⋙ G).map decodeMiddle
  rw [← Category.assoc, middleFG.inv_hom_id, Category.id_comp]

private theorem left_transport :
    direct.hom.τ₁ ≫ finalLeft = (F ⋙ G).map decodeLeft := by
  change direct.hom.τ₁ ≫ (EG.f ≫ finalMiddle) = _
  rw [← Category.assoc, direct.hom.comm₁₂, Category.assoc, middle_transport]
  change (F ⋙ G).map E.f ≫ (F ⋙ G).map decodeMiddle = (F ⋙ G).map (E.f ≫ decodeMiddle)
  exact ((F ⋙ G).map_comp E.f decodeMiddle).symm

private theorem right_transport :
    direct.hom.τ₃ ≫ finalRight = (F ⋙ G).map decodeRight := by
  rw [homologyExtensionMapFunctorIso_hom_τ₃]
  change (connectingKernelMapFunctorIso hS (F ⋙ G) 0 1 hij).hom ≫
    (kernel.ι (hG.δ 0 1 hij) ≫ (rightFG.hom ≫ (F ⋙ G).map residueIso.hom)) = _
  rw [← Category.assoc, connectingKernelMapFunctorIso_hom_ι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp]
  rfl

private theorem successive_eq_direct : successive = direct.hom :=
  homologyExtensionMapFunctorIso_comp hS F G (-1) 0 1 hki hij

private theorem direct_left_value :
    finalLeft.hom (direct.hom.τ₁.hom (ULift.up (ULift.up quotientClass))) =
      ULift.up (ULift.up (2 : ℤ)) := by
  have h := ConcreteCategory.congr_hom left_transport (ULift.up (ULift.up quotientClass))
  change finalLeft.hom (direct.hom.τ₁.hom (ULift.up (ULift.up quotientClass))) =
    ULift.up (ULift.up (decodeLeft.hom quotientClass)) at h
  exact h.trans (congrArg (fun x : ℤ => ULift.up (ULift.up x)) left_value)

private theorem direct_middle_value :
    finalMiddle.hom (direct.hom.τ₂.hom (ULift.up (ULift.up (E.f.hom quotientClass)))) =
      ULift.up (ULift.up (2 : ℤ)) := by
  have h := ConcreteCategory.congr_hom middle_transport
    (ULift.up (ULift.up (E.f.hom quotientClass)))
  change finalMiddle.hom
      (direct.hom.τ₂.hom (ULift.up (ULift.up (E.f.hom quotientClass)))) =
    ULift.up (ULift.up (decodeLeft.hom quotientClass)) at h
  exact h.trans (congrArg (fun x : ℤ => ULift.up (ULift.up x)) left_value)

private theorem direct_right_value :
    finalRight.hom (direct.hom.τ₃.hom (ULift.up (ULift.up kernelClass))) =
      ULift.up (ULift.up (1 : ZMod 2)) := by
  have h := ConcreteCategory.congr_hom right_transport (ULift.up (ULift.up kernelClass))
  change finalRight.hom (direct.hom.τ₃.hom (ULift.up (ULift.up kernelClass))) =
    ULift.up (ULift.up (decodeRight.hom kernelClass)) at h
  exact h.trans (congrArg (fun x : ZMod 2 => ULift.up (ULift.up x)) kernel_value)

private def φ : S ⟶ S := (3 : ℕ) • (𝟙 S)
private abbrev η := homologyExtensionSequenceMap φ hS hS (-1) 0 1 hki hij
private theorem η_middle : η.τ₂ = (3 : ℕ) • (𝟙 E.X₂) := by
  rw [homologyExtensionSequenceMap_τ₂]
  have hτ (n : ℕ) : (n • (𝟙 S)).τ₂ = n • (𝟙 S.X₂) := by
    induction n with
    | zero => rw [zero_nsmul, ShortComplex.zero_τ₂, zero_nsmul]
    | succ n ih =>
      rw [succ_nsmul, ShortComplex.add_τ₂, ih, ShortComplex.id_τ₂, succ_nsmul]
  have hφ : φ.τ₂ = (3 : ℕ) • (𝟙 S.X₂) := hτ 3
  rw [hφ]
  change (HomologicalComplex.homologyFunctor C c 0).map ((3 : ℕ) • (𝟙 S.X₂)) =
    (3 : ℕ) • (𝟙 ((HomologicalComplex.homologyFunctor C c 0).obj S.X₂))
  rw [CategoryTheory.Functor.map_nsmul,
    (HomologicalComplex.homologyFunctor C c 0).map_id S.X₂]

private theorem triple_value : decodeMiddle.hom (η.τ₂.hom (E.f.hom quotientClass)) = 6 := by
  rw [η_middle]
  change decodeMiddle.hom ((3 : ℕ) • (E.f.hom quotientClass)) = 6
  rw [map_nsmul]
  change (3 : ℕ) • (decodeLeft.hom quotientClass) = 6
  rw [left_value]
  norm_num

private theorem direct_triple_value :
    finalMiddle.hom
      (direct.hom.τ₂.hom (ULift.up (ULift.up (η.τ₂.hom (E.f.hom quotientClass))))) =
        ULift.up (ULift.up (6 : ℤ)) := by
  have h := ConcreteCategory.congr_hom middle_transport
    (ULift.up (ULift.up (η.τ₂.hom (E.f.hom quotientClass))))
  change finalMiddle.hom
    (direct.hom.τ₂.hom (ULift.up (ULift.up (η.τ₂.hom (E.f.hom quotientClass))))) =
      ULift.up (ULift.up (decodeMiddle.hom (η.τ₂.hom (E.f.hom quotientClass)))) at h
  exact h.trans (congrArg (fun x : ℤ => ULift.up (ULift.up x)) triple_value)

-- Each input is constructed in the source extension before either comparison.
example : decodeLeft.hom quotientClass = (2 : ℤ) := left_value
example : decodeRight.hom kernelClass = (1 : ZMod 2) := kernel_value
example : ¬ ∃ s : E.X₃ ⟶ E.X₂, s ≫ E.g = 𝟙 E.X₃ := extension_nonsplit

example : successive = direct.hom := successive_eq_direct

example : finalLeft.hom (successive.τ₁.hom (ULift.up (ULift.up quotientClass))) =
    ULift.up (ULift.up (2 : ℤ)) := by
  rw [successive_eq_direct]
  exact direct_left_value

example : finalMiddle.hom
    (successive.τ₂.hom (ULift.up (ULift.up (E.f.hom quotientClass)))) =
      ULift.up (ULift.up (2 : ℤ)) := by
  rw [successive_eq_direct]
  exact direct_middle_value

example : finalRight.hom (successive.τ₃.hom (ULift.up (ULift.up kernelClass))) =
    ULift.up (ULift.up (1 : ZMod 2)) := by
  rw [successive_eq_direct]
  exact direct_right_value

example : finalMiddle.hom
    (successive.τ₂.hom (ULift.up (ULift.up (η.τ₂.hom (E.f.hom quotientClass))))) =
      ULift.up (ULift.up (6 : ℤ)) := by
  rw [successive_eq_direct]
  exact direct_triple_value

example : successive.τ₁.hom (ULift.up (ULift.up quotientClass)) ≠ 0 := by
  intro h
  have hv := congrArg finalLeft.hom h
  rw [successive_eq_direct] at hv
  rw [direct_left_value, map_zero] at hv
  have hd := congrArg (fun x : (F ⋙ G).obj Z => x.down.down) hv
  exact (by decide : (2 : ℤ) ≠ 0) hd

example : successive.τ₃.hom (ULift.up (ULift.up kernelClass)) ≠ 0 := by
  intro h
  have hv := congrArg finalRight.hom h
  rw [successive_eq_direct] at hv
  rw [direct_right_value, map_zero] at hv
  have hd := congrArg (fun x : (F ⋙ G).obj N => x.down.down) hv
  exact one_ne_zero hd

-- The explicit native iterated-to-composite complex comparison also commutes.
example :
    successive ≫ homologyExtensionSequenceMap
      (S.mapNatIso (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c)).hom
      hG (hS.map_of_exact ((F ⋙ G).mapHomologicalComplex c))
      (-1) 0 1 hki hij = direct.hom :=
  homologyExtensionMapFunctorIso_comp_comparison hS F G (-1) 0 1 hki hij

end HomologyExtensionFunctorCompositionTests
