/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.ChainGradedPairingHomology
import MathlibExt.Algebra.Homology.ChainComplexAugmentationHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero degree-zero pairing into an integer tensor complex

The free complex ℤ --×2→ ℤ in nonnegative degrees one and zero augments to ℤ/2.
Pair the integer tensor unit with this complex by the identity map of their
actual tensor complex. The source homology classes are represented by the
integer unit. The induced cycle and homology pairings have the pure-tensor
value 1 ⊗ 1, whose canonical target homology coordinate is 1 in ℤ/2.
All binary coproduct and tensor-cokernel instances are native module-category
instances; no pairing-descent or homology-isomorphism certificate is supplied.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.ChainPairingHomology

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := 𝟙_ C
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)
private abbrev shape := ComplexShape.down ℕ
private def twice : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private def reduce : Z ⟶ N := ModuleCat.ofHom ((Int.castAddHom (ZMod 2)).toIntLinearMap)

private lemma twice_value (z : Z) : twice.hom z = (2 : ℤ) * z := by
  simpa only [twice, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    LinearMap.id_apply, two_mul] using (two_smul ℤ z)

private lemma reduce_value (z : Z) : reduce.hom z = (z : ZMod 2) := rfl

private lemma twice_reduce : twice ≫ reduce = 0 := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero]
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, LinearMap.zero_apply, twice_value, reduce_value, Int.cast_mul]
  rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

private lemma reduce_epi : Epi reduce := by
  apply (ModuleCat.epi_iff_surjective reduce).2
  intro a
  obtain ⟨z, hz⟩ :=
    (ZMod.intCast_surjective : Function.Surjective (Int.cast : ℤ → ZMod 2)) a
  exact ⟨z, (reduce_value z).trans hz⟩

private lemma coefficient_exact : (ShortComplex.mk twice reduce twice_reduce).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro z hz
  change (z : ZMod 2) = 0 at hz
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
  refine ⟨a, ?_⟩
  change (2 : ℤ) * a = z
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

private abbrev L := HomologicalComplex.tensorUnit C shape
private abbrev B := HomologicalComplex.tensorObj L Q
private abbrev P : HomologicalComplex.ChainGradedPairing L Q B := 𝟙 B
private abbrev unitor : B ≅ Q := HomologicalComplex.leftUnitor Q
private abbrev eQ : Q.homology 0 ≅ N :=
  ChainComplex.homologyZeroIsoOfPreservedAugmentation (𝟭 C) augment
private abbrev eL : L.homology 0 ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℕ) Z
private abbrev eB : B.homology 0 ≅ N :=
  HomologicalComplex.homologyMapIso unitor 0 ≪≫ eQ

private def zeroCycleMap (K : ChainComplex C ℕ) : K.X 0 ⟶ K.cycles 0 :=
  K.liftCycles (𝟙 (K.X 0)) 0 ChainComplex.next_nat_zero (by
    rw [Category.id_comp, K.shape 0 0 (by decide)])

private lemma zeroCycleMap_i (K : ChainComplex C ℕ) :
    zeroCycleMap K ≫ K.iCycles 0 = 𝟙 (K.X 0) :=
  K.liftCycles_i (𝟙 (K.X 0)) 0 ChainComplex.next_nat_zero _

private def lCycle : L.cycles 0 := (zeroCycleMap L).hom (1 : ℤ)
private def qCycle : Q.cycles 0 := (zeroCycleMap Q).hom (1 : ℤ)
private def leftClass : L.homology 0 := (L.homologyπ 0).hom lCycle
private def rightClass : Q.homology 0 := (Q.homologyπ 0).hom qCycle
private def pairCycle : B.cycles 0 :=
  (P.pairCyclesOfChainMap 0 0).hom (lCycle ⊗ₜ[ℤ] qCycle)
private def pairedClass : B.homology 0 :=
  (P.pairHomologyOfChainMap 0 0).hom (leftClass ⊗ₜ[ℤ] rightClass)
private def rawTensor : B.X 0 :=
  (ιTensorObj L Q 0 0 0 rfl).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

private lemma lCycle_i : (L.iCycles 0).hom lCycle = (1 : ℤ) := by
  have h := congrArg (fun f : L.X 0 ⟶ L.X 0 => f.hom (1 : ℤ))
    (zeroCycleMap_i L)
  change (L.iCycles 0).hom lCycle = (1 : ℤ) at h
  exact h

private lemma qCycle_i : (Q.iCycles 0).hom qCycle = (1 : ℤ) := by
  have h := congrArg (fun f : Q.X 0 ⟶ Q.X 0 => f.hom (1 : Q.X 0))
    (zeroCycleMap_i Q)
  change (Q.iCycles 0).hom qCycle = (1 : ℤ) at h
  exact h

private lemma cycleClass_opcycles (K : ChainComplex C ℕ) :
    zeroCycleMap K ≫ K.homologyπ 0 = K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
  apply (cancel_mono K.isoHomologyι₀.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change zeroCycleMap K ≫ K.homologyπ 0 ≫ K.homologyι 0 = K.pOpcycles 0
  rw [K.homology_π_ι, ← Category.assoc, zeroCycleMap_i, Category.id_comp]

private lemma rightClass_value : eQ.hom.hom rightClass = (1 : ZMod 2) := by
  have h := ChainComplex.pOpcycles_homologyZeroIsoOfPreservedAugmentation_hom
    (𝟭 C) augment
  have hs : zeroCycleMap Q ≫ Q.homologyπ 0 ≫ eQ.hom = reduce := by
    rw [← Category.assoc, cycleClass_opcycles, Category.assoc]
    exact h
  have hv := congrArg (fun f : Q.X 0 ⟶ N => f.hom (1 : Q.X 0)) hs
  change eQ.hom.hom rightClass = reduce.hom (1 : ℤ) at hv
  exact hv.trans (reduce_value 1)

private lemma leftClass_value : eL.hom.hom leftClass = (1 : ℤ) := by
  have h := HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom
    shape (0 : ℕ) Z
  have hv := congrArg (fun f : L.cycles 0 ⟶ Z => f.hom lCycle) h
  change eL.hom.hom leftClass =
    (HomologicalComplex.singleObjCyclesSelfIso shape 0 Z).hom.hom lCycle at hv
  have hs := HomologicalComplex.singleObjCyclesSelfIso_hom shape (0 : ℕ) Z
  have hh := congrArg (fun f : L.cycles 0 ⟶ Z => f.hom lCycle) hs
  change (HomologicalComplex.singleObjCyclesSelfIso shape 0 Z).hom.hom lCycle =
    (HomologicalComplex.singleObjXSelf shape 0 Z).hom.hom ((L.iCycles 0).hom lCycle) at hh
  have he :
      (HomologicalComplex.singleObjXSelf shape 0 Z).hom.hom ((L.iCycles 0).hom lCycle) =
        (1 : ℤ) := by
    rw [lCycle_i]
    rfl
  exact hv.trans (hh.trans he)

private lemma pairCycle_i : (B.iCycles 0).hom pairCycle = rawTensor := by
  have h := ConcreteCategory.congr_hom (P.pairCyclesOfChainMap_i 0 0) (lCycle ⊗ₜ[ℤ] qCycle)
  simp only [ConcreteCategory.comp_apply] at h
  have ht := ModuleCat.MonoidalCategory.tensorHom_tmul
    (L.iCycles 0) (Q.iCycles 0) lCycle qCycle
  rw [lCycle_i, qCycle_i] at ht
  have hp : P.pair 0 0 = ιTensorObj L Q 0 0 0 rfl := by
    change ιTensorObj L Q 0 0 0 rfl ≫ (𝟙 B : B ⟶ B).f 0 = _
    rw [HomologicalComplex.id_f, Category.comp_id]
  rw [ht, hp] at h
  exact h

private lemma unitor_inv_one : unitor.inv.f 0 (1 : ℤ) = rawTensor := by
  have h : unitor.inv.f 0 = (λ_ (Q.X 0)).inv ≫
      ((singleObjXSelf shape 0 (𝟙_ C)).inv ▷ Q.X 0) ≫
        ιTensorObj L Q 0 0 0 rfl := by
    change (HomologicalComplex.leftUnitor' Q).inv 0 = _
    exact HomologicalComplex.leftUnitor'_inv Q 0
  have hv := congrArg (fun f : Q.X 0 ⟶ B.X 0 => f.hom (1 : ℤ)) h
  change (unitor.inv.f 0).hom (1 : ℤ) =
    (ιTensorObj L Q 0 0 0 rfl).hom
      (((singleObjXSelf shape 0 (𝟙_ C)).inv ▷ Q.X 0).hom
        (((λ_ (Q.X 0)).inv).hom (1 : ℤ))) at hv
  rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply] at hv
  have ht := ModuleCat.MonoidalCategory.whiskerRight_apply
    (singleObjXSelf shape 0 (𝟙_ C)).inv (Q.X 0) (1 : ℤ) (1 : ℤ)
  change ((singleObjXSelf shape 0 (𝟙_ C)).inv ▷ Q.X 0).hom
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) =
    (singleObjXSelf shape 0 (𝟙_ C)).inv.hom (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) at ht
  have hunit : (singleObjXSelf shape 0 (𝟙_ C)).inv.hom (1 : ℤ) = (1 : ℤ) := rfl
  rw [hunit] at ht
  exact hv.trans (congrArg (ιTensorObj L Q 0 0 0 rfl).hom ht)

private lemma unitor_raw_value : unitor.hom.f 0 rawTensor = (1 : ℤ) := by
  have h : unitor.inv.f 0 ≫ unitor.hom.f 0 = 𝟙 (Q.X 0) :=
    congrArg (fun f : Q ⟶ Q => f.f 0) unitor.inv_hom_id
  have hv := congrArg (fun f : Q.X 0 ⟶ Q.X 0 => f.hom (1 : Q.X 0)) h
  change (unitor.hom.f 0).hom ((unitor.inv.f 0).hom (1 : ℤ)) = (1 : ℤ) at hv
  rw [unitor_inv_one] at hv
  exact hv

private lemma pairedClass_cycle :
    pairedClass = (B.homologyπ 0).hom pairCycle := by
  have h := congrArg
    (fun f : L.cycles 0 ⊗ Q.cycles 0 ⟶ B.homology 0 => f.hom (lCycle ⊗ₜ[ℤ] qCycle))
    (P.tensor_homologyπ_comp_pairHomologyOfChainMap 0 0)
  change (P.pairHomologyOfChainMap 0 0).hom
      ((L.homologyπ 0 ⊗ₘ Q.homologyπ 0).hom (lCycle ⊗ₜ[ℤ] qCycle)) =
    (B.homologyπ 0).hom ((P.pairCyclesOfChainMap 0 0).hom (lCycle ⊗ₜ[ℤ] qCycle)) at h
  rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul] at h
  exact h

private lemma mapped_pairCycle :
    (HomologicalComplex.cyclesMap unitor.hom 0).hom pairCycle = qCycle := by
  apply (ModuleCat.mono_iff_injective (Q.iCycles 0)).1 inferInstance
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i unitor.hom 0) pairCycle
  simp only [ConcreteCategory.comp_apply] at h
  rw [pairCycle_i, unitor_raw_value] at h
  exact h.trans qCycle_i.symm

private lemma pairing_value : eB.hom.hom pairedClass = (1 : ZMod 2) := by
  rw [pairedClass_cycle]
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality unitor.hom 0) pairCycle
  simp only [ConcreteCategory.comp_apply] at h
  rw [mapped_pairCycle] at h
  change eQ.hom.hom
    ((HomologicalComplex.homologyMap unitor.hom 0).hom
      ((B.homologyπ 0).hom pairCycle)) = _
  exact (congrArg eQ.hom.hom h).trans rightClass_value

example : eL.hom.hom leftClass = (1 : ℤ) := leftClass_value
example : eQ.hom.hom rightClass = (1 : ZMod 2) := rightClass_value

example : leftClass ≠ 0 := by
  intro h
  have hv := congrArg eL.hom.hom h
  rw [leftClass_value, map_zero] at hv
  exact (by decide : (1 : ℤ) ≠ 0) hv

example : rightClass ≠ 0 := by
  intro h
  have hv := congrArg eQ.hom.hom h
  rw [rightClass_value, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

example : (B.iCycles 0).hom pairCycle = rawTensor := pairCycle_i
example : pairedClass = (B.homologyπ 0).hom pairCycle := pairedClass_cycle
example : eB.hom.hom pairedClass = (1 : ZMod 2) := pairing_value

example : pairedClass ≠ 0 := by
  intro h
  have hv := congrArg eB.hom.hom h
  rw [pairing_value, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

end MathlibExtTest.ChainPairingHomology
