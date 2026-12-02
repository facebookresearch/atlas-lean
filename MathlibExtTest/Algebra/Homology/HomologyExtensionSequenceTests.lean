/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyExtensionSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A nonsplit integer homology extension

The coefficient sequence ℤ --×2→ ℤ → ℤ/2 is short exact and nonsplit.
Place it in degree zero of integer-indexed chain complexes. The canonical
homology extension detects the quotient class of 1 by the injection value 2,
and the kernel class obtained from 1 by its residue value 1. Its final map
has no section. Multiplication by 3 induces a nonidentity map of extensions:
the middle value is 3, the injected left class has value 6, and the right
residue class remains 1.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace HomologyExtensionSequenceTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev N := ModuleCat.of ℤ (ZMod 2)
private abbrev shape := ComplexShape.down ℤ

private abbrev double : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private abbrev residue : Z ⟶ N :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 2)).toIntLinearMap)

private lemma double_residue : double ≫ residue = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change residue.hom (double.hom z) = 0
  change (((2 : ℤ) * z : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  exact zero_mul _

private lemma double_mono : Mono double := by
  apply (ModuleCat.mono_iff_injective double).2
  change Function.Injective (fun z : ℤ => (2 : ℤ) * z)
  intro x y h
  change (2 : ℤ) * x = (2 : ℤ) * y at h
  omega

private lemma residue_epi : Epi residue := by
  apply (ModuleCat.epi_iff_surjective residue).2
  intro z
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := 2) (show ZMod 2 from z)
  refine ⟨a, ?_⟩
  change (a : ZMod 2) = z
  exact ha

private abbrev coefficients := ShortComplex.mk double residue double_residue

private theorem coefficients_shortExact : coefficients.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff coefficients).2
    intro z hz
    change (z : ZMod 2) = 0 at hz
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
    refine ⟨a, ?_⟩
    change (2 : ℤ) * a = z
    exact ha.symm
  mono_f := double_mono
  epi_g := residue_epi

private abbrev single := HomologicalComplex.single C shape (0 : ℤ)
private abbrev sequence := coefficients.map single

private theorem sequence_shortExact : sequence.ShortExact :=
  coefficients_shortExact.map_of_exact single

private theorem h10 : shape.Rel (1 : ℤ) 0 := by decide
private theorem h0n : shape.Rel (0 : ℤ) (-1) := by decide

private abbrev extension :=
  sequence_shortExact.homologyExtensionSequence (1 : ℤ) 0 (-1) h10 h0n
private abbrev previousBoundary := sequence_shortExact.δ (1 : ℤ) 0 h10
private abbrev nextBoundary := sequence_shortExact.δ (0 : ℤ) (-1) h0n

private def middleIso : extension.X₂ ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) Z

private def residueIso : sequence.X₃.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) N

private def decodeMiddle : extension.X₂ ⟶ Z := middleIso.hom
private def decodeLeft : extension.X₁ ⟶ Z := extension.f ≫ decodeMiddle
private def decodeRight : extension.X₃ ⟶ N := kernel.ι nextBoundary ≫ residueIso.hom

private def oneClass : extension.X₂ := middleIso.inv.hom (1 : ℤ)
private def quotientClass : extension.X₁ :=
  (cokernel.π previousBoundary).hom oneClass
private def kernelClass : extension.X₃ := extension.g.hom oneClass

private lemma oneClass_value : decodeMiddle.hom oneClass = (1 : ℤ) :=
  ModuleCat.hom_inv_apply middleIso (1 : ℤ)

private lemma left_characteristic :
    cokernel.π previousBoundary ≫ decodeLeft = decodeMiddle ≫ double := by
  let H : C := (single.obj Z).homology 0
  let e : H ≅ Z := HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) Z
  have hc : cokernel.π previousBoundary ≫ extension.f =
      HomologicalComplex.homologyMap (single.map double) 0 :=
    sequence_shortExact.homologyExtensionSequence_π_f (1 : ℤ) 0 (-1) h10 h0n
  have hn : HomologicalComplex.homologyMap (single.map double) 0 ≫ e.hom =
      e.hom ≫ double :=
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) double
  change cokernel.π previousBoundary ≫ (extension.f ≫ e.hom) = e.hom ≫ double
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m : H ⟶ H => m ≫ e.hom) hc).trans hn)

private lemma right_characteristic :
    extension.g ≫ decodeRight = decodeMiddle ≫ residue := by
  let H : C := (single.obj Z).homology 0
  let HN : C := (single.obj N).homology 0
  let e : H ≅ Z := HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) Z
  let eN : HN ≅ N := HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) N
  have hc : extension.g ≫ kernel.ι nextBoundary =
      HomologicalComplex.homologyMap (single.map residue) 0 :=
    sequence_shortExact.homologyExtensionSequence_g_ι (1 : ℤ) 0 (-1) h10 h0n
  have hn : HomologicalComplex.homologyMap (single.map residue) 0 ≫ eN.hom =
      e.hom ≫ residue :=
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) residue
  change extension.g ≫ (kernel.ι nextBoundary ≫ eN.hom) = e.hom ≫ residue
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m : H ⟶ HN => m ≫ eN.hom) hc).trans hn)

private lemma left_class_value : decodeLeft.hom quotientClass = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_characteristic oneClass
  simp only [ConcreteCategory.comp_apply] at h
  change decodeLeft.hom quotientClass = double.hom (decodeMiddle.hom oneClass) at h
  rw [oneClass_value] at h
  exact h.trans (by rfl)

private lemma right_value (z : extension.X₂) :
    decodeRight.hom (extension.g.hom z) = (decodeMiddle.hom z : ZMod 2) := by
  have h := ConcreteCategory.congr_hom right_characteristic z
  simp only [ConcreteCategory.comp_apply] at h
  exact h

private lemma right_class_value : decodeRight.hom kernelClass = (1 : ZMod 2) := by
  change decodeRight.hom (extension.g.hom oneClass) = _
  rw [right_value, oneClass_value]
  rfl

private lemma kernelClass_two : kernelClass + kernelClass = 0 := by
  let A : C := sequence.X₃.homology 0
  let B : C := sequence.X₁.homology (-1)
  let δ : A ⟶ B := nextBoundary
  have hk : Mono (kernel.ι δ) :=
    mono_of_isLimit_fork (c := KernelFork.ofι (kernel.ι δ) (kernel.condition δ))
      (kernelIsKernel δ)
  have hfac : decodeRight ≫ residueIso.inv = kernel.ι δ := by
    change (kernel.ι δ ≫ residueIso.hom) ≫ residueIso.inv = kernel.ι δ
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun m : A ⟶ A => kernel.ι δ ≫ m) residueIso.hom_inv_id).trans
        (Category.comp_id _))
  have hm : Mono decodeRight :=
    @mono_of_mono_fac C _ _ _ _ _ _ _ hk hfac
  have hi : Function.Injective decodeRight.hom :=
    (ModuleCat.mono_iff_injective decodeRight).1 hm
  apply hi
  rw [map_add, map_zero, right_class_value]
  rfl

example : extension.ShortExact :=
  sequence_shortExact.homologyExtensionSequence_shortExact (1 : ℤ) 0 (-1) h10 h0n

example : decodeLeft.hom quotientClass = (2 : ℤ) := left_class_value

example : quotientClass ≠ 0 := by
  intro h
  have hv := congrArg decodeLeft.hom h
  rw [left_class_value, map_zero] at hv
  exact (by decide : (2 : ℤ) ≠ 0) hv

example : decodeRight.hom kernelClass = (1 : ZMod 2) := right_class_value

example : kernelClass ≠ 0 := by
  intro h
  have hv := congrArg decodeRight.hom h
  rw [right_class_value, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

example : ¬ ∃ s : extension.X₃ ⟶ extension.X₂, s ≫ extension.g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  have h := congrArg (fun z : extension.X₃ => decodeMiddle.hom (s.hom z)) kernelClass_two
  rw [map_add, map_add, map_zero, map_zero] at h
  change decodeMiddle.hom (s.hom kernelClass) + decodeMiddle.hom (s.hom kernelClass) = 0 at h
  let z : ℤ := decodeMiddle.hom (s.hom kernelClass)
  have hz2 : z + z = 0 := h
  have hzInt : z = 0 := by omega
  have hz : decodeMiddle.hom (s.hom kernelClass) = 0 := hzInt
  have hr := ConcreteCategory.congr_hom hs kernelClass
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hr
  have hv := congrArg decodeRight.hom hr
  rw [right_value, hz, right_class_value] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

private def coefficientMap : coefficients ⟶ coefficients := (3 : ℤ) • 𝟙 coefficients
private def sequenceMap : sequence ⟶ sequence := single.mapShortComplex.map coefficientMap
private abbrev extensionMap := ShortComplex.ShortExact.homologyExtensionSequenceMap
  sequenceMap sequence_shortExact sequence_shortExact (1 : ℤ) 0 (-1) h10 h0n

private lemma mapped_middle (z : extension.X₂) :
    decodeMiddle.hom (extensionMap.τ₂.hom z) = (3 : ℤ) * decodeMiddle.hom z := by
  have he : extensionMap.τ₂ = HomologicalComplex.homologyMap sequenceMap.τ₂ 0 :=
    ShortComplex.ShortExact.homologyExtensionSequenceMap_τ₂
      sequenceMap sequence_shortExact sequence_shortExact (1 : ℤ) 0 (-1) h10 h0n
  rw [he]
  have hp : coefficientMap.τ₂ = (3 : ℤ) • 𝟙 Z := by
    let π : ShortComplex C ⥤ C := ShortComplex.π₂
    have hπ : π.Additive := ⟨by intros; rfl⟩
    have hsmul := @CategoryTheory.Functor.map_zsmul
      (ShortComplex C) C _ _ _ _ π hπ coefficients coefficients
      (𝟙 coefficients) (3 : ℤ)
    change π.map ((3 : ℤ) • 𝟙 coefficients) = _
    exact hsmul.trans (congrArg (fun f : Z ⟶ Z => (3 : ℤ) • f)
      (CategoryTheory.Functor.map_id π coefficients))
  have hseq : sequenceMap.τ₂ = single.map ((3 : ℤ) • 𝟙 Z) := by
    change single.map coefficientMap.τ₂ = _
    exact congrArg (fun m : Z ⟶ Z => single.map m) hp
  rw [hseq]
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    shape (0 : ℤ) ((3 : ℤ) • 𝟙 Z)
  change HomologicalComplex.homologyMap (single.map ((3 : ℤ) • 𝟙 Z)) 0 ≫ decodeMiddle =
    decodeMiddle ≫ ((3 : ℤ) • 𝟙 Z) at hn
  have hv := congrArg (fun m : extension.X₂ ⟶ Z => m.hom z) hn
  change decodeMiddle.hom
    ((HomologicalComplex.homologyMap (single.map ((3 : ℤ) • 𝟙 Z)) 0).hom z) =
      ((3 : ℤ) • 𝟙 Z).hom (decodeMiddle.hom z) at hv
  have h3 (x : ℤ) : ((3 : ℤ) • 𝟙 Z).hom x = (3 : ℤ) * x := by
    rw [ModuleCat.hom_smul, ModuleCat.hom_id]
    change (((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x) = (3 : ℤ) * x
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact smul_eq_mul _ _
  exact hv.trans (h3 _)

private def source : ShortComplex.ShortExactSequences (ChainComplex C ℤ) :=
  ⟨sequence, sequence_shortExact⟩
private def sourceMap : source ⟶ source := ⟨sequenceMap⟩

example :
    decodeMiddle.hom
      (((HomologicalComplex.HomologySequence.extensionFunctor (C := C) (c := shape)
        (1 : ℤ) 0 (-1) h10 h0n).map sourceMap).hom.τ₂.hom oneClass) = (3 : ℤ) := by
  change decodeMiddle.hom (extensionMap.τ₂.hom oneClass) = _
  rw [mapped_middle, oneClass_value]
  norm_num

example : decodeLeft.hom (extensionMap.τ₁.hom quotientClass) = (6 : ℤ) := by
  have h := ConcreteCategory.congr_hom extensionMap.comm₁₂ quotientClass
  simp only [ConcreteCategory.comp_apply] at h
  have hd := congrArg decodeMiddle.hom h
  change decodeLeft.hom (extensionMap.τ₁.hom quotientClass) =
    decodeMiddle.hom (extensionMap.τ₂.hom (extension.f.hom quotientClass)) at hd
  rw [mapped_middle] at hd
  change decodeLeft.hom (extensionMap.τ₁.hom quotientClass) =
    (3 : ℤ) * decodeLeft.hom quotientClass at hd
  rw [left_class_value] at hd
  exact hd.trans (by norm_num)

example : decodeRight.hom (extensionMap.τ₃.hom kernelClass) = (1 : ZMod 2) := by
  have h := ConcreteCategory.congr_hom extensionMap.comm₂₃ oneClass
  simp only [ConcreteCategory.comp_apply] at h
  have hd := congrArg decodeRight.hom h
  change decodeRight.hom (extension.g.hom (extensionMap.τ₂.hom oneClass)) =
    decodeRight.hom (extensionMap.τ₃.hom kernelClass) at hd
  rw [right_value, mapped_middle, oneClass_value] at hd
  exact hd.symm.trans (by decide)

end HomologyExtensionSequenceTests
