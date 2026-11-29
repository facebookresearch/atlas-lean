/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomologyExtensionSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Coefficient maps on a lifted homology extension class

Use the actual short exact coefficient sequence with lifted integer carriers
and quotient `ZMod 2`, placed in degree zero of integer-indexed chain complexes.
The canonical homology extension has a nonzero degree-one Ext class: a zero
class would give a section, contradicting its integral middle coordinate and
the nonzero right class of order two.

The threefold coefficient map preserves this class, while the twofold map
kills it. These maps come from the homology extension functor. Their actual
left, middle and right coordinates are computed at the lifted generators.
The scalar ring and shape have universe zero and the module carriers have
universe one.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ZeroObject

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.HomologyExtensionCoefficients

private abbrev C := ModuleCat.{1} ℤ
private abbrev Z : C :=
  letI : Module ℤ (ULift.{1} ℤ) := (AddCommGroup.uniqueIntModule (ULift.{1} ℤ)).default
  ModuleCat.of ℤ (ULift.{1} ℤ)
private abbrev N : C :=
  letI : Module ℤ (ULift.{1} (ZMod 2)) :=
    (AddCommGroup.uniqueIntModule (ULift.{1} (ZMod 2))).default
  ModuleCat.of ℤ (ULift.{1} (ZMod 2))
private instance : Module ℤ Z := Z.isModule
private instance : Module ℤ N := N.isModule
private abbrev shape := ComplexShape.down ℤ
private abbrev oneZ : Z := ULift.up (1 : ℤ)
private abbrev oneN : N := ULift.up (1 : ZMod 2)

private def double : Z ⟶ Z := ModuleCat.ofHom
  { toFun z := ULift.up (z.down + z.down)
    map_add' x y := by
      apply ULift.ext
      exact add_add_add_comm x.down y.down x.down y.down
    map_smul' r z := by
      apply ULift.ext
      exact (smul_add r z.down z.down).symm }

private def residueAdd : Z →+ N where
  toFun z := ULift.up (z.down : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    apply ULift.ext
    exact Int.cast_add x.down y.down

private def residue : Z ⟶ N := ModuleCat.ofHom residueAdd.toIntLinearMap

private lemma double_residue : double ≫ residue = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  change ((z.down + z.down : ℤ) : ZMod 2) = 0
  exact (Int.cast_add z.down z.down).trans (ZModModule.add_self (z.down : ZMod 2))

private lemma double_mono : Mono double := by
  apply (ModuleCat.mono_iff_injective double).mpr
  intro x y h
  apply ULift.ext
  have hv := congrArg ULift.down h
  change x.down + x.down = y.down + y.down at hv
  omega

private lemma residue_epi : Epi residue := by
  apply (ModuleCat.epi_iff_surjective residue).mpr
  intro n
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective n.down
  exact ⟨ULift.up z, ULift.ext hz⟩

private abbrev coefficients := ShortComplex.mk double residue double_residue

private theorem coefficients_exact : coefficients.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff coefficients).mpr
    intro z hz
    have hc : (z.down : ZMod 2) = 0 := congrArg ULift.down hz
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.down 2).mp hc
    refine ⟨ULift.up a, ?_⟩
    apply ULift.ext
    exact (two_mul a).symm.trans ha.symm
  mono_f := double_mono
  epi_g := residue_epi

private abbrev single := HomologicalComplex.single C shape (0 : ℤ)
private abbrev sequence := coefficients.map single
private theorem sequence_exact : sequence.ShortExact := coefficients_exact.map_of_exact single
private theorem h10 : shape.Rel (1 : ℤ) 0 := by decide
private theorem h0n : shape.Rel (0 : ℤ) (-1) := by decide

private abbrev extension := sequence_exact.homologyExtensionSequence (1 : ℤ) 0 (-1) h10 h0n
private abbrev previousBoundary := sequence_exact.δ (1 : ℤ) 0 h10
private abbrev nextBoundary := sequence_exact.δ (0 : ℤ) (-1) h0n
private theorem extension_exact : extension.ShortExact :=
  sequence_exact.homologyExtensionSequence_shortExact (1 : ℤ) 0 (-1) h10 h0n

private def middleIso : extension.X₂ ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) Z
private def rightIso : sequence.X₃.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) N
private def decodeMiddle : extension.X₂ ⟶ Z := middleIso.hom
private def decodeLeft : extension.X₁ ⟶ Z := extension.f ≫ decodeMiddle
private def decodeRight : extension.X₃ ⟶ N := kernel.ι nextBoundary ≫ rightIso.hom
private def oneClass : extension.X₂ := middleIso.inv.hom oneZ
private def leftClass : extension.X₁ := (cokernel.π previousBoundary).hom oneClass
private def rightClass : extension.X₃ := extension.g.hom oneClass

private lemma middle_value : decodeMiddle.hom oneClass = oneZ :=
  ModuleCat.hom_inv_apply middleIso oneZ

private lemma left_characteristic :
    cokernel.π previousBoundary ≫ decodeLeft = decodeMiddle ≫ double := by
  have h := sequence_exact.homologyExtensionSequence_π_f (1 : ℤ) 0 (-1) h10 h0n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : sequence.X₁.homology 0 ⟶ extension.X₂ => f ≫ decodeMiddle) h).trans
      (HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) double))

private lemma right_characteristic : extension.g ≫ decodeRight = decodeMiddle ≫ residue := by
  have h := sequence_exact.homologyExtensionSequence_g_ι (1 : ℤ) 0 (-1) h10 h0n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : extension.X₂ ⟶ sequence.X₃.homology 0 => f ≫ rightIso.hom) h).trans
      (HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) residue))

private lemma left_value : (decodeLeft.hom leftClass).down = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_characteristic oneClass
  have hv := (congrArg ULift.down h).trans
    (congrArg (fun z : Z => (double.hom z).down) middle_value)
  exact hv.trans (by decide : (double.hom oneZ).down = (2 : ℤ))

private lemma right_value : decodeRight.hom rightClass = oneN :=
  (ConcreteCategory.congr_hom right_characteristic oneClass).trans
    (congrArg residue.hom middle_value)

private instance decodeRight_mono : Mono decodeRight := by
  dsimp only [decodeRight]
  infer_instance

private lemma right_two (x : extension.X₃) : x + x = 0 := by
  apply (ModuleCat.mono_iff_injective decodeRight).mp inferInstance
  have h : decodeRight.hom x + decodeRight.hom x = 0 := by
    apply ULift.ext
    exact ZModModule.add_self (decodeRight.hom x).down
  exact (decodeRight.hom.map_add x x).trans (h.trans decodeRight.hom.map_zero.symm)

private lemma no_section : ¬ ∃ s : extension.X₃ ⟶ extension.X₂, s ≫ extension.g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  have h := congrArg (fun x : extension.X₃ => decodeMiddle.hom (s.hom x)) (right_two rightClass)
  have hz : (decodeMiddle.hom (s.hom rightClass)).down = 0 := by
    have hv := congrArg ULift.down h
    simp only [map_add, map_zero] at hv
    omega
  have hz' : decodeMiddle.hom (s.hom rightClass) = 0 := ULift.ext hz
  have hzero : decodeRight.hom (extension.g.hom (s.hom rightClass)) = 0 :=
    (ConcreteCategory.congr_hom right_characteristic (s.hom rightClass)).trans
      ((congrArg residue.hom hz').trans residue.hom.map_zero)
  have hr := ConcreteCategory.congr_hom hs rightClass
  have he : oneN = 0 := right_value.symm.trans
    ((congrArg decodeRight.hom hr).symm.trans hzero)
  exact one_ne_zero (congrArg ULift.down he)

private abbrev extensionClass : Ext.{1} extension.X₃ extension.X₁ 1 := extension_exact.extClass

private lemma extensionClass_ne_zero : extensionClass ≠ 0 := by
  intro he
  have hx : (Ext.mk₀ (𝟙 extension.X₃)).comp extensionClass (zero_add 1) = 0 :=
    (Ext.mk₀_id_comp extensionClass).trans he
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ extension.X₃ extension_exact
    (Ext.mk₀ (𝟙 extension.X₃)) (zero_add 1) hx
  let s : extension.X₃ ⟶ extension.X₂ := Ext.addEquiv₀ x₂
  have hs : s ≫ extension.g = 𝟙 extension.X₃ := by
    apply Ext.addEquiv₀.symm.injective
    change Ext.mk₀ (s ≫ extension.g) = Ext.mk₀ (𝟙 extension.X₃)
    exact (Ext.mk₀_comp_mk₀ s extension.g).symm.trans
      ((congrArg (fun z : Ext extension.X₃ extension.X₂ 0 =>
        z.comp (Ext.mk₀ extension.g) (add_zero 0)) (Ext.mk₀_addEquiv₀_apply x₂)).trans hx₂)
  exact no_section ⟨s, hs⟩

private def sequenceMap (n : ℕ) : sequence ⟶ sequence := n • 𝟙 sequence
private abbrev extensionMap (n : ℕ) := ShortComplex.ShortExact.homologyExtensionSequenceMap
  (sequenceMap n) sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n

private lemma homology_nsmul (n : ℕ) (K : ChainComplex C ℤ) :
    HomologicalComplex.homologyMap (n • 𝟙 K) (0 : ℤ) = n • 𝟙 (K.homology 0) :=
  (Functor.map_nsmul (HomologicalComplex.homologyFunctor C shape (0 : ℤ))
    (n := n) (f := 𝟙 K)).trans
      (congrArg (fun f : K.homology 0 ⟶ K.homology 0 => n • f)
        ((HomologicalComplex.homologyFunctor C shape (0 : ℤ)).map_id K))

private lemma map_left (n : ℕ) : (extensionMap n).τ₁ = n • 𝟙 extension.X₁ := by
  apply (cancel_epi (cokernel.π previousBoundary)).mp
  have h := ShortComplex.ShortExact.homologyExtensionSequenceMap_π
    (sequenceMap n) sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n
  have hm : HomologicalComplex.homologyMap (sequenceMap n).τ₁ (0 : ℤ) =
      n • 𝟙 (sequence.X₁.homology 0) := homology_nsmul n sequence.X₁
  rw [h, hm]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

private lemma map_middle (n : ℕ) : (extensionMap n).τ₂ = n • 𝟙 extension.X₂ :=
  (ShortComplex.ShortExact.homologyExtensionSequenceMap_τ₂
    (sequenceMap n) sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n).trans
      (homology_nsmul n sequence.X₂)

private lemma map_right (n : ℕ) : (extensionMap n).τ₃ = n • 𝟙 extension.X₃ := by
  apply (cancel_mono (kernel.ι nextBoundary)).mp
  have h := ShortComplex.ShortExact.homologyExtensionSequenceMap_ι
    (sequenceMap n) sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n
  have hm : HomologicalComplex.homologyMap (sequenceMap n).τ₃ (0 : ℤ) =
      n • 𝟙 (sequence.X₃.homology 0) := homology_nsmul n sequence.X₃
  rw [h, hm]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

private lemma right_map_two : (extensionMap 2).τ₃ = 0 := by
  rw [map_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℕ) • x = 0
  exact (two_nsmul x).trans (right_two x)

private lemma right_map_three : (extensionMap 3).τ₃ = 𝟙 extension.X₃ := by
  rw [map_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℕ) • x = x
  have htwo : (2 : ℕ) • x = 0 := (two_nsmul x).trans (right_two x)
  exact (add_nsmul x 2 1).trans
    ((congrArg (fun y : extension.X₃ => y + (1 : ℕ) • x) htwo).trans
      ((zero_add _).trans (one_nsmul x)))

private lemma class_preserved :
    extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁) (add_zero 1) = extensionClass := by
  have h := extension_exact.extClass_naturality extension_exact (extensionMap 3)
  rw [right_map_three, Ext.mk₀_id_comp] at h
  exact h

private lemma class_killed :
    extensionClass.comp (Ext.mk₀ (extensionMap 2).τ₁) (add_zero 1) = 0 := by
  have h := extension_exact.extClass_naturality extension_exact (extensionMap 2)
  rw [right_map_two, Ext.mk₀_zero, Ext.zero_comp] at h
  exact h

private def source : ShortComplex.ShortExactSequences (ChainComplex C ℤ) :=
  ⟨sequence, sequence_exact⟩
private def sourceMap (n : ℕ) : source ⟶ source := ⟨sequenceMap n⟩

example : extension.ShortExact := extension_exact

example : (decodeLeft.hom leftClass).down = (2 : ℤ) := left_value

example : (decodeRight.hom rightClass).down = (1 : ZMod 2) :=
  congrArg ULift.down right_value

example : extensionClass ≠ 0 := extensionClass_ne_zero

example : extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁) (add_zero 1) = extensionClass :=
  class_preserved

example : extensionClass.comp (Ext.mk₀ (extensionMap 2).τ₁) (add_zero 1) = 0 := class_killed

example : (extensionMap 3).τ₃ = 𝟙 extension.X₃ := right_map_three

example : (extensionMap 2).τ₃ = 0 := right_map_two

example : (decodeMiddle.hom ((extensionMap 3).τ₂.hom oneClass)).down = (3 : ℤ) := by
  rw [map_middle]
  have h := decodeMiddle.hom.map_nsmul oneClass 3
  change (decodeMiddle.hom ((3 : ℕ) • oneClass)).down = (3 : ℤ)
  exact (congrArg ULift.down h).trans
    ((congrArg (fun z : Z => ((3 : ℕ) • z).down) middle_value).trans (by decide))

example : (decodeLeft.hom ((extensionMap 3).τ₁.hom leftClass)).down = (6 : ℤ) := by
  rw [map_left]
  have h := decodeLeft.hom.map_nsmul leftClass 3
  change (decodeLeft.hom ((3 : ℕ) • leftClass)).down = (6 : ℤ)
  exact (congrArg ULift.down h).trans
    ((congrArg (fun z : ℤ => (3 : ℕ) • z) left_value).trans (by decide))

example : (decodeRight.hom ((extensionMap 3).τ₃.hom rightClass)).down = (1 : ZMod 2) := by
  rw [right_map_three]
  exact congrArg ULift.down right_value

example : (decodeRight.hom ((extensionMap 2).τ₃.hom rightClass)).down = 0 := by
  rw [right_map_two]
  rfl

example :
    (decodeMiddle.hom
      (((ShortComplex.ShortExact.homologyExtensionFunctor (C := C) (c := shape)
        (1 : ℤ) 0 (-1) h10 h0n).map (sourceMap 3)).hom.τ₂.hom oneClass)).down = (3 : ℤ) := by
  change (decodeMiddle.hom ((extensionMap 3).τ₂.hom oneClass)).down = (3 : ℤ)
  rw [map_middle]
  have h := decodeMiddle.hom.map_nsmul oneClass 3
  exact (congrArg ULift.down h).trans
    ((congrArg (fun z : Z => ((3 : ℕ) • z).down) middle_value).trans (by decide))

end MathlibExtTest.HomologyExtensionCoefficients
