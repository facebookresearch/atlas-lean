/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selected tensor kernel and cokernel comparisons on torsion matrices

The functor U = (ℤ/6) ⊗[ℤ] − acts on the actual category of integer modules. It does
not preserve all kernels: multiplication by 6 on ℤ is monic, but its image under U is
zero on a nonzero object.

For A = ℤ/4, the matrix sequence k(z) = (z, −2z), q(x,y) = 2x+y has a genuine
splitting r(x,y) = x, s(z) = (0,z). Native mapping of that splitting earns preservation
of this particular kernel and cokernel. Their canonical comparisons retain nonzero
pure-tensor classes, detected through ℤ/6 ⊗[ℤ] ℤ/4 → ℤ/2.

No globally coefficient-changed spectral object or global homology-preservation
instance is constructed. The selected universal properties are derived from these maps.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace SelectedTensorTorsionComparisons

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 4)
private abbrev B : C := ModuleCat.of ℤ (ZMod 4 × ZMod 4)
private abbrev Q : C := ModuleCat.of ℤ (ZMod 6)
private abbrev T : C := ModuleCat.of ℤ (ZMod 2)
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev U : C ⥤ C := tensorLeft Q

private def k : A ⟶ B := ModuleCat.ofHom
  ((LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4).prod
    (-(2 : ZMod 4) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4)))

private def q : B ⟶ A := ModuleCat.ofHom
  ((2 : ZMod 4) • LinearMap.fst ℤ (ZMod 4) (ZMod 4) +
    LinearMap.snd ℤ (ZMod 4) (ZMod 4))

private def r : B ⟶ A := ModuleCat.ofHom (LinearMap.fst ℤ (ZMod 4) (ZMod 4))

private def s : A ⟶ B := ModuleCat.ofHom
  ((0 : ZMod 4 →ₗ[ℤ] ZMod 4).prod (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

@[simp] private theorem k_apply (z : ZMod 4) : k.hom z = (z, -(2 : ZMod 4) * z) := rfl
@[simp] private theorem q_apply (z : ZMod 4 × ZMod 4) : q.hom z = 2 * z.1 + z.2 := rfl
@[simp] private theorem r_apply (z : ZMod 4 × ZMod 4) : r.hom z = z.1 := rfl
@[simp] private theorem s_apply (z : ZMod 4) : s.hom z = (0, z) := rfl

private theorem k_one : k (1 : ZMod 4) = ((1, 2) : ZMod 4 × ZMod 4) := by
  change ((1 : ZMod 4), -(2 : ZMod 4) * 1) = (1, 2)
  apply Prod.ext
  · rfl
  · decide

private theorem q_zero_one : q ((0, 1) : ZMod 4 × ZMod 4) = 1 := by
  change (2 : ZMod 4) * 0 + 1 = 1
  decide

private theorem k_q : k ≫ q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (2 : ZMod 4) * z + -(2 : ZMod 4) * z = 0
  ring

private def S : ShortComplex C := ShortComplex.mk k q k_q

private def splitting : S.Splitting where
  r := r
  s := s
  f_r := by
    change k ≫ r = 𝟙 A
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  s_g := by
    change s ≫ q = 𝟙 A
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (2 : ZMod 4) * 0 + z = z
    simp
  id := by
    change r ≫ k + q ≫ s = 𝟙 B
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (z.1, -(2 : ZMod 4) * z.1) + (0, 2 * z.1 + z.2) = z
    apply Prod.ext
    · change z.1 + 0 = z.1
      exact add_zero _
    · change -(2 : ZMod 4) * z.1 + (2 * z.1 + z.2) = z.2
      ring

private instance selectedKernel : PreservesLimit (parallelPair q 0) U := by
  apply preservesLimit_of_preserves_limit_cone splitting.fIsKernel
  exact ((KernelFork.ofι k k_q).isLimitMapConeEquiv U).symm
    (splitting.map U).fIsKernel

private instance selectedCokernel : PreservesColimit (parallelPair k 0) U := by
  apply preservesColimit_of_preserves_colimit_cocone splitting.gIsCokernel
  exact ((CokernelCofork.ofπ q k_q).isColimitMapCoconeEquiv U).symm
    (splitting.map U).gIsCokernel

private def sourceKernelIso : A ≅ kernel q :=
  IsLimit.conePointUniqueUpToIso
    (s := KernelFork.ofι k k_q)
    (t := KernelFork.ofι (kernel.ι q) (kernel.condition q))
    splitting.fIsKernel (kernelIsKernel q)

private theorem sourceKernelIso_hom_ι : sourceKernelIso.hom ≫ kernel.ι q = k := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (s := KernelFork.ofι k k_q)
    (t := KernelFork.ofι (kernel.ι q) (kernel.condition q))
    splitting.fIsKernel (kernelIsKernel q) WalkingParallelPair.zero
  change sourceKernelIso.hom ≫ kernel.ι q = k at h
  exact h

private def sourceCokernelIso : cokernel k ≅ A :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel k) splitting.gIsCokernel

private theorem π_sourceCokernelIso_hom : cokernel.π k ≫ sourceCokernelIso.hom = q :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel k) splitting.gIsCokernel
    WalkingParallelPair.one

private def targetKernelIso : U.obj A ≅ kernel (U.map q) :=
  U.mapIso sourceKernelIso ≪≫ PreservesKernel.iso U q

private theorem targetKernelIso_hom_ι : targetKernelIso.hom ≫ kernel.ι (U.map q) = U.map k := by
  have h : (PreservesKernel.iso U q).hom ≫ kernel.ι (U.map q) = U.map (kernel.ι q) := by
    apply (cancel_epi (PreservesKernel.iso U q).inv).1
    rw [Iso.inv_hom_id_assoc]
    exact (PreservesKernel.iso_inv_ι U q).symm
  dsimp only [targetKernelIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, h, ← U.map_comp, sourceKernelIso_hom_ι]

private def targetCokernelIso : cokernel (U.map k) ≅ U.obj A :=
  (PreservesCokernel.iso U k).symm ≪≫ U.mapIso sourceCokernelIso

private theorem π_targetCokernelIso_hom :
    cokernel.π (U.map k) ≫ targetCokernelIso.hom = U.map q := by
  have h : cokernel.π (U.map k) ≫ (PreservesCokernel.iso U k).inv =
      U.map (cokernel.π k) := by
    apply (cancel_mono (PreservesCokernel.iso U k).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (PreservesCokernel.π_iso_hom U k).symm
  dsimp only [targetCokernelIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h, ← U.map_comp, π_sourceCokernelIso_hom]

private def reduce6 : ZMod 6 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private def reduce4 : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private def pairForm : ZMod 6 →ₗ[ℤ] ZMod 4 →ₗ[ℤ] ZMod 2 where
  toFun x :=
    { toFun := fun y => reduce6 x * reduce4 y
      map_add' := by intro y z; simp only [map_add, mul_add]
      map_smul' := by
        intro a y
        simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change reduce6 (x + y) * reduce4 z =
      reduce6 x * reduce4 z + reduce6 y * reduce4 z
    rw [map_add, add_mul]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change reduce6 (a • x) * reduce4 z = (RingHom.id ℤ) a • (reduce6 x * reduce4 z)
    simp only [map_smul, smul_mul_assoc, RingHom.id_apply]

private def detect : U.obj A ⟶ T := ModuleCat.ofHom (TensorProduct.lift pairForm)

@[simp] private theorem detect_tmul (x : ZMod 6) (y : ZMod 4) :
    detect.hom (x ⊗ₜ[ℤ] y) = reduce6 x * reduce4 y := rfl

private def oneTensor : U.obj A := (1 : ZMod 6) ⊗ₜ[ℤ] (1 : ZMod 4)

private theorem detect_oneTensor : detect.hom oneTensor = 1 := by
  change TensorProduct.lift pairForm ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ZMod 4)) = 1
  rw [TensorProduct.lift.tmul]
  change reduce6 1 * reduce4 1 = 1
  simp [reduce6, reduce4]

private theorem oneTensor_ne_zero : oneTensor ≠ 0 := by
  intro h
  have hz : detect.hom oneTensor = 0 :=
    (congrArg (fun x : U.obj A => detect.hom x) h).trans detect.hom.map_zero
  have : (1 : ZMod 2) = 0 := detect_oneTensor.symm.trans hz
  exact (by decide : (1 : ZMod 2) ≠ 0) this

private def kernelElement : (kernel (U.map q) : C) := targetKernelIso.hom oneTensor
private def quotientElement : (cokernel (U.map k) : C) :=
  cokernel.π (U.map k) ((1 : ZMod 6) ⊗ₜ[ℤ] ((0, 1) : ZMod 4 × ZMod 4))

private theorem mapped_k_oneTensor : (U.map k) oneTensor =
    (1 : ZMod 6) ⊗ₜ[ℤ] ((1, 2) : ZMod 4 × ZMod 4) := by
  change (Q ◁ k) ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ZMod 4)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, k_one]

example : q ((1, 2) : ZMod 4 × ZMod 4) = 0 := by
  change (2 : ZMod 4) * 1 + 2 = 0
  decide
example : q ((1, 1) : ZMod 4 × ZMod 4) ≠ 0 := by
  change (2 : ZMod 4) * 1 + 1 ≠ 0
  decide
example : detect oneTensor = 1 := detect_oneTensor

example : kernel.ι (U.map q) kernelElement =
    (1 : ZMod 6) ⊗ₜ[ℤ] ((1, 2) : ZMod 4 × ZMod 4) := by
  have h := ConcreteCategory.congr_hom targetKernelIso_hom_ι oneTensor
  have h' : kernel.ι (U.map q) kernelElement = (U.map k) oneTensor := by
    simpa only [kernelElement, ModuleCat.comp_apply] using h
  exact h'.trans mapped_k_oneTensor

example : kernelElement ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective targetKernelIso.hom).1 (by infer_instance)
  exact oneTensor_ne_zero (hi (by simpa only [kernelElement, map_zero] using h))

example : (U.map r) (kernel.ι (U.map q) kernelElement) = oneTensor := by
  have h := ConcreteCategory.congr_hom targetKernelIso_hom_ι oneTensor
  have hx := congrArg (fun x : U.obj B => (U.map r) x) h
  have hy : (U.map r) (kernel.ι (U.map q) kernelElement) =
      (U.map r) ((U.map k) oneTensor) := by
    simpa only [kernelElement, ModuleCat.comp_apply] using hx
  rw [mapped_k_oneTensor] at hy
  have hr : (U.map r) ((1 : ZMod 6) ⊗ₜ[ℤ] ((1, 2) : ZMod 4 × ZMod 4)) =
      oneTensor := by
    calc
      _ = (1 : ZMod 6) ⊗ₜ[ℤ] r.hom ((1, 2) : ZMod 4 × ZMod 4) :=
        ModuleCat.MonoidalCategory.whiskerLeft_apply Q r (1 : ZMod 6)
          ((1, 2) : ZMod 4 × ZMod 4)
      _ = oneTensor := rfl
  exact hy.trans hr

private theorem quotientElement_value : targetCokernelIso.hom quotientElement = oneTensor := by
  have h := ConcreteCategory.congr_hom π_targetCokernelIso_hom
    ((1 : ZMod 6) ⊗ₜ[ℤ] ((0, 1) : ZMod 4 × ZMod 4))
  have h' : targetCokernelIso.hom quotientElement =
      (U.map q) ((1 : ZMod 6) ⊗ₜ[ℤ] ((0, 1) : ZMod 4 × ZMod 4)) := by
    simpa only [quotientElement, ModuleCat.comp_apply] using h
  have hq : (U.map q) ((1 : ZMod 6) ⊗ₜ[ℤ] ((0, 1) : ZMod 4 × ZMod 4)) =
      oneTensor := by
    calc
      _ = (1 : ZMod 6) ⊗ₜ[ℤ] q.hom ((0, 1) : ZMod 4 × ZMod 4) :=
        ModuleCat.MonoidalCategory.whiskerLeft_apply Q q (1 : ZMod 6)
          ((0, 1) : ZMod 4 × ZMod 4)
      _ = oneTensor :=
        congrArg (fun z : ZMod 4 => (1 : ZMod 6) ⊗ₜ[ℤ] z) q_zero_one
  exact h'.trans hq

example : targetCokernelIso.hom quotientElement = oneTensor := quotientElement_value
example : detect (targetCokernelIso.hom quotientElement) = 1 := by
  change detect.hom (targetCokernelIso.hom quotientElement) = 1
  rw [quotientElement_value, detect_oneTensor]

example : quotientElement ≠ 0 := by
  intro h
  exact oneTensor_ne_zero (by simpa only [h, map_zero] using quotientElement_value.symm)

private def six : Z ⟶ Z := ModuleCat.ofHom
  ((6 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

@[simp] private theorem six_apply (z : ℤ) : six.hom z = (6 : ℕ) • z := rfl

private theorem six_mono : Mono six := by
  apply (ModuleCat.mono_iff_injective six).2
  intro x y h
  change six.hom x = six.hom y at h
  have hsmul : (6 : ℕ) • (x : ℤ) = (6 : ℕ) • (y : ℤ) :=
    (six_apply x).symm.trans (h.trans (six_apply y))
  have hx : (6 : ℤ) * (x : ℤ) = 6 * (y : ℤ) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hsmul
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) hx

private theorem mapped_six_zero : U.map six = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x z
  change (Q ◁ six) (x ⊗ₜ[ℤ] z) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, six_apply, ← TensorProduct.smul_tmul]
  have hring : (6 : ZMod 6) * (x : ZMod 6) = 0 := by
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul]
  have hsmul : (6 : ℕ) • (x : ZMod 6) = 0 := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hring
  have hx : (6 : ℕ) • x = 0 := hsmul
  rw [hx, TensorProduct.zero_tmul]

private theorem unitTensor_ne_zero :
    ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ) : U.obj Z) ≠ 0 := by
  intro h
  have he := congrArg (fun x : U.obj Z => TensorProduct.rid ℤ (ZMod 6) x) h
  have : (1 : ZMod 6) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using he
  exact (by decide : (1 : ZMod 6) ≠ 0) this

private theorem mapped_six_not_mono : ¬ Mono (U.map six) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (U.map six)).1 h
  have hm : (U.map six).hom = 0 :=
    congrArg (fun f : U.obj Z ⟶ U.obj Z => f.hom) mapped_six_zero
  have hz : (U.map six) ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = (U.map six) 0 := by
    change (U.map six).hom ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = (U.map six).hom 0
    simp only [hm, LinearMap.zero_apply]
  exact unitTensor_ne_zero (hi hz)

example : Mono six := six_mono
example : U.map six = 0 := mapped_six_zero

example : ¬ U.PreservesHomology := by
  intro h
  let : U.PreservesHomology := h
  let : Mono six := six_mono
  exact mapped_six_not_mono (by infer_instance)

end SelectedTensorTorsionComparisons
