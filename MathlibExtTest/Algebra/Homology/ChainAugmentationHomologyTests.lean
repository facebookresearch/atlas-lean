/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplexAugmentationHomology
public import MathlibExt.Algebra.Homology.ChainComplexDegreeOneNormalization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.ZMod.Basic

/-!
# Nonzero homology of a nonflat mapped augmentation

The free integer complex ℤ --×2→ ℤ in degrees one and zero augments to ℤ/2.
Tensoring its augmentation with ℤ/2 has nonzero homology in both degrees zero
and one. The canonical zero-degree comparison reads the residue class of a
pure tensor, and the canonical degree-one kernel comparison reads a nonzero
cycle. Both values come from raw pure tensors and the actual augmentation maps.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.ChainAugmentationHomology

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)
private def twice : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private def reduce : Z ⟶ N := ModuleCat.ofHom ((Int.castAddHom (ZMod 2)).toIntLinearMap)

private lemma twice_value (z : Z) : twice.hom z = (2 : ℤ) * z := by
  simpa only [twice, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply, two_mul]
    using (two_smul ℤ z)

private lemma twice_apply (z : Z) : twice z = (2 : ℤ) * z := twice_value z

private lemma reduce_value (z : Z) : reduce.hom z = (z : ZMod 2) := rfl

private lemma reduce_apply (z : Z) : reduce z = (z : ZMod 2) := rfl

private lemma twice_reduce : twice ≫ reduce = 0 := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero]
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, LinearMap.zero_apply, twice_value, reduce_value, Int.cast_mul]
  rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

private lemma twice_mono : Mono twice := by
  apply (ModuleCat.mono_iff_injective twice).2
  intro x y h
  rw [twice_apply, twice_apply] at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private lemma reduce_epi : Epi reduce := by
  apply (ModuleCat.epi_iff_surjective reduce).2
  intro a
  obtain ⟨z, hz⟩ :=
    (ZMod.intCast_surjective : Function.Surjective (Int.cast : ℤ → ZMod 2)) a
  exact ⟨z, (reduce_apply z).trans hz⟩

private abbrev coefficientSequence := ShortComplex.mk twice reduce twice_reduce
private lemma coefficient_exact : coefficientSequence.Exact := by
  apply (ShortComplex.moduleCat_exact_iff coefficientSequence).2
  intro z hz
  rw [reduce_apply] at hz
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
  refine ⟨a, ?_⟩
  rw [twice_apply]
  exact ha.symm

private abbrev terms : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private abbrev differential : ∀ n, terms (n + 1) ⟶ terms n
  | 0 => twice
  | _ + 1 => 0

private abbrev Q : ChainComplex C ℕ := ChainComplex.of terms differential (by
  intro n
  cases n with
  | zero => exact zero_comp
  | succ n => exact zero_comp)

private def augmentComponent : ∀ n, Q.X n ⟶ ((ChainComplex.single₀ C).obj N).X n
  | 0 => reduce
  | _ + 1 => 0

private def augment : Q ⟶ (ChainComplex.single₀ C).obj N :=
  ChainComplex.ofHom augmentComponent (by
    intro n
    cases n with
    | zero =>
      change (0 : Z ⟶ (0 : C)) ≫ 0 = twice ≫ reduce
      exact zero_comp.trans twice_reduce.symm
    | succ n => simp [Q, ChainComplex.of_d, differential,
        HomologicalComplex.single_obj_d, augmentComponent])

private instance : QuasiIsoAt augment 0 :=
  (ChainComplex.quasiIsoAt_zero_iff_exact_and_epi_augmentation augment).2
    ⟨coefficient_exact, reduce_epi⟩

private lemma source_one_exact : Q.ExactAt 1 := by
  apply (HomologicalComplex.exactAt_iff' Q 2 1 0
    (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)).2
  change (ShortComplex.mk (0 : (0 : C) ⟶ Z) twice (by simp)).Exact
  exact (ShortComplex.exact_iff_mono _ rfl).2 twice_mono

private instance : QuasiIsoAt augment 1 := by
  apply (quasiIsoAt_iff_isIso_homologyMap augment 1).2
  have hQ := source_one_exact.isZero_homology
  have hN := (ChainComplex.exactAt_succ_single_obj N 0).isZero_homology
  refine ⟨⟨0, ?_, ?_⟩⟩
  · exact comp_zero.trans (hQ.eq_of_src 0 (𝟙 _))
  · exact zero_comp.trans (hN.eq_of_src 0 (𝟙 _))

private abbrev F : C ⥤ C := tensorLeft N
private abbrev K : ChainComplex C ℕ := (F.mapHomologicalComplex (.down ℕ)).obj Q
private abbrev e₀ := ChainComplex.homologyZeroIsoOfPreservedAugmentation F augment
private abbrev e₁ := ChainComplex.homologyOneIsoOfPreservedKernelTail F augment

private def multiply : F.obj N ⟶ N :=
  ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 2))

private def degreeZeroClass : K.homology 0 :=
  K.isoHomologyι₀.inv.hom ((K.pOpcycles 0).hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)))

private lemma degreeZero_value :
    multiply.hom (e₀.hom.hom degreeZeroClass) = (1 : ZMod 2) := by
  have h := ChainComplex.pOpcycles_homologyZeroIsoOfPreservedAugmentation_hom F augment
  let t : K.X 0 := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)
  have hv := congrArg (fun f : K.X 0 ⟶ F.obj N => f.hom t) h
  change e₀.hom.hom degreeZeroClass = (F.map (augment.f 0)).hom t at hv
  have hmap : (F.map (augment.f 0)).hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2)) := by
    change (N ◁ reduce).hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = _
    have hr : reduce.hom (1 : ℤ) = (1 : ZMod 2) := by
      change ((1 : ℤ) : ZMod 2) = 1
      rfl
    have ht := ModuleCat.MonoidalCategory.whiskerLeft_apply N reduce
      (1 : ZMod 2) (1 : ℤ)
    change (N ◁ reduce).hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      (1 : ZMod 2) ⊗ₜ[ℤ] reduce.hom (1 : ℤ) at ht
    exact ht.trans (congrArg (fun a : ZMod 2 => (1 : ZMod 2) ⊗ₜ[ℤ] a) hr)
  refine (congrArg multiply.hom (hv.trans hmap)).trans ?_
  change LinearMap.mul' ℤ (ZMod 2)
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2)) = 1
  simp only [LinearMap.mul'_apply, mul_one]

private def kernelLift : Q.X 1 ⟶ kernel (augment.f 0) :=
  kernel.lift (augment.f 0) (Q.d 1 0)
    (by rw [← augment.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])

private instance : Mono kernelLift := by
  have hd : Q.d 1 0 = twice := ChainComplex.of_d terms differential (0 : ℕ)
  let _ : Mono (Q.d 1 0) := by rw [hd]; exact twice_mono
  exact mono_of_mono_fac (kernel.lift_ι _ _ _)

private instance : Epi kernelLift := ChainComplex.epi_kernelLift_augmentation augment

private instance : IsIso kernelLift := isIso_of_mono_of_epi kernelLift

private lemma FtwiceZero : F.map twice = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a z
  have ha : (2 : ℤ) • a = 0 := by
    have htwo : (2 : ZMod 2) = 0 := by decide
    simpa only [zsmul_eq_mul, Int.cast_ofNat, htwo] using (zero_mul (show ZMod 2 from a))
  have ht := ModuleCat.MonoidalCategory.whiskerLeft_apply N twice a z
  have hz : (2 : ℤ) * z = (2 : ℤ) • z := by rw [two_mul, two_smul]
  calc
    (F.map twice).hom (a ⊗ₜ[ℤ] z) = a ⊗ₜ[ℤ] twice z := ht
    _ = a ⊗ₜ[ℤ] ((2 : ℤ) • z) :=
      congrArg (fun q : ℤ => a ⊗ₜ[ℤ] q) ((twice_apply z).trans hz)
    _ = ((2 : ℤ) • a) ⊗ₜ[ℤ] z := (TensorProduct.smul_tmul (2 : ℤ) a z).symm
    _ = 0 := by rw [ha, TensorProduct.zero_tmul]

private lemma mapped_d_zero : K.d 1 0 = 0 := by
  change F.map (Q.d 1 0) = 0
  have hd : Q.d 1 0 = twice := ChainComplex.of_d terms differential (0 : ℕ)
  exact (congrArg (fun f : Z ⟶ Z => F.map f) hd).trans FtwiceZero

private def oneCycle : K.X 1 ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 (K.X 1)) 0 (ChainComplex.next_nat_succ 0) (by
    rw [mapped_d_zero, CategoryTheory.Limits.comp_zero])

private def degreeOneClass : K.homology 1 :=
  (K.homologyπ 1).hom (oneCycle.hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)))

private lemma oneCycle_i : oneCycle ≫ K.iCycles 1 = 𝟙 (K.X 1) :=
  K.liftCycles_i (𝟙 (K.X 1)) 0 (ChainComplex.next_nat_succ 0) _

private def detectOne : kernel (F.map (kernel.ι (augment.f 0))) ⟶ N :=
  kernel.ι (F.map (kernel.ι (augment.f 0))) ≫ inv (F.map kernelLift) ≫
    ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 2)).toLinearMap)

private lemma degreeOne_value :
    detectOne.hom (e₁.hom.hom degreeOneClass) = (1 : ZMod 2) := by
  let t : K.X 1 := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)
  have h := ChainComplex.homologyπ_homologyOneIsoOfPreservedKernelTail_hom_ι F augment
  have hv := congrArg (fun f : K.cycles 1 ⟶ F.obj (kernel (augment.f 0)) =>
    f.hom (oneCycle.hom t)) h
  change (kernel.ι (F.map (kernel.ι (augment.f 0)))).hom
      (e₁.hom.hom degreeOneClass) =
    (F.map kernelLift).hom ((K.iCycles 1).hom (oneCycle.hom t)) at hv
  have hi := congrArg (fun f : K.X 1 ⟶ K.X 1 => f.hom t) oneCycle_i
  change (K.iCycles 1).hom (oneCycle.hom t) = t at hi
  rw [hi] at hv
  change (TensorProduct.rid ℤ (ZMod 2))
    ((inv (F.map kernelLift)).hom
      ((kernel.ι (F.map (kernel.ι (augment.f 0)))).hom
        (e₁.hom.hom degreeOneClass))) = _
  rw [hv]
  have hx : (inv (F.map kernelLift)).hom ((F.map kernelLift).hom t) = t :=
    ModuleCat.inv_hom_apply (asIso (F.map kernelLift)) t
  exact (congrArg (TensorProduct.rid ℤ (ZMod 2)) hx).trans (by
    simpa only [t, one_smul] using TensorProduct.rid_tmul (1 : ZMod 2) (1 : ℤ))

example : ∀ n, Projective (Q.X n) := by
  intro n
  cases n with
  | zero =>
    change Projective Z
    exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  | succ n =>
    cases n with
    | zero =>
      change Projective Z
      exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
    | succ n =>
      change Projective (0 : C)
      infer_instance

example : multiply.hom (e₀.hom.hom degreeZeroClass) = (1 : ZMod 2) := degreeZero_value

example : degreeZeroClass ≠ 0 := by
  intro h
  have hv := congrArg (fun z => multiply.hom (e₀.hom.hom z)) h
  rw [degreeZero_value, map_zero, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

example : detectOne.hom (e₁.hom.hom degreeOneClass) = (1 : ZMod 2) := degreeOne_value

example : degreeOneClass ≠ 0 := by
  intro h
  have hv := congrArg (fun z => detectOne.hom (e₁.hom.hom z)) h
  rw [degreeOne_value, map_zero, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

example : e₁.hom.hom degreeOneClass ≠ 0 := by
  intro h
  have hv := congrArg detectOne.hom h
  rw [degreeOne_value, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

end MathlibExtTest.ChainAugmentationHomology

end
