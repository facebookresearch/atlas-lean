/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Preadditive.SplitProjector
import Mathlib.Algebra.Category.ModuleCat.Abelian
meta import Mathlib.Tactic.NormNum

/-!
# Surviving quotient coordinates of an integer projector

The idempotent diag(1,0) on ℤ² kills the second coordinate and fixes the first.
Its actual cokernel–kernel comparison sends the class of (0,7) to the kernel
element with inclusion (0,7), whereas the class of (7,0) vanishes. The inverse
comparison returns that surviving quotient class. The commuting map diag(2,3)
then sends this kernel element to the one with inclusion (0,21).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SplitProjectorClients

private abbrev X := ModuleCat.of ℤ (ℤ × ℤ)

private def p : X ⟶ X := ModuleCat.ofHom
  { toFun := fun x => (x.1, 0)
    map_add' _ _ := rfl
    map_smul' r x := by
      change (r * x.1, 0) = (r * x.1, r * 0)
      simp only [mul_zero] }

private theorem idempotent : p ≫ p = p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def comparison :
    cokernel (C := ModuleCat.{0} ℤ) p ≅ kernel (C := ModuleCat.{0} ℤ) p :=
  projectorCokernelIsoKernel p idempotent

private theorem forward_inclusion (x : X) :
    (kernel.ι p).hom (comparison.hom.hom ((cokernel.π p).hom x)) = x - p.hom x := by
  have h : (cokernel.π p ≫ comparison.hom) ≫ kernel.ι p = 𝟙 X - p := by
    change (cokernel.π p ≫ (projectorCokernelIsoKernel p idempotent).hom) ≫
      kernel.ι p = 𝟙 X - p
    rw [projectorCokernelIsoKernel_π_hom, projectorKernelRetraction_ι]
  have hx := congrArg (fun f : X ⟶ X => f.hom x) h
  change (kernel.ι p).hom (comparison.hom.hom ((cokernel.π p).hom x)) =
    x - p.hom x at hx
  exact hx

private def survivor : cokernel (C := ModuleCat.{0} ℤ) p := (cokernel.π p).hom ((0, 7) : X)

private def kernelSurvivor : kernel (C := ModuleCat.{0} ℤ) p := comparison.hom.hom survivor

private theorem survivor_inclusion :
    (kernel.ι p).hom kernelSurvivor = ((0, 7) : X) := by
  have h := forward_inclusion ((0, 7) : X)
  have hp : p.hom ((0, 7) : X) = 0 := rfl
  rw [hp, sub_zero] at h
  exact h

private def vertical : X ⟶ X := ModuleCat.ofHom
  { toFun := fun x => (2 * x.1, 3 * x.2)
    map_add' x y := by
      apply Prod.ext
      · change 2 * (x.1 + y.1) = 2 * x.1 + 2 * y.1
        exact mul_add 2 x.1 y.1
      · change 3 * (x.2 + y.2) = 3 * x.2 + 3 * y.2
        exact mul_add 3 x.2 y.2
    map_smul' r x := by
      change (2 * (r * x.1), 3 * (r * x.2)) = (r * (2 * x.1), r * (3 * x.2))
      simp only [← mul_assoc, mul_comm 2 r, mul_comm 3 r] }

private theorem intertwines : p ≫ vertical = vertical ≫ p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 * x.1, 3 * 0) = (2 * x.1, 0)
  simp only [mul_zero]

private def kernelMap : kernel (C := ModuleCat.{0} ℤ) p ⟶ kernel (C := ModuleCat.{0} ℤ) p :=
  mappedProjectorKernelMap (𝟭 (ModuleCat ℤ)) (𝟭 (ModuleCat ℤ)) p p vertical intertwines

private theorem mapped_survivor :
    (kernel.ι p).hom (kernelMap.hom kernelSurvivor) = ((0, 21) : X) := by
  have h := congrArg (fun f : kernel (C := ModuleCat.{0} ℤ) p ⟶ X => f.hom kernelSurvivor)
    (mappedProjectorKernelMap_ι (𝟭 (ModuleCat ℤ)) (𝟭 (ModuleCat ℤ)) p p
      vertical intertwines)
  change (kernel.ι p).hom (kernelMap.hom kernelSurvivor) =
    vertical.hom ((kernel.ι p).hom kernelSurvivor) at h
  rw [survivor_inclusion] at h
  exact h

example : p.hom ((7, 0) : X) = ((7, 0) : X) := rfl

example : (cokernel.π p).hom ((7, 0) : X) = 0 := by
  have h := congrArg (fun f : X ⟶ cokernel (C := ModuleCat.{0} ℤ) p => f.hom ((7, 0) : X))
    (cokernel.condition p)
  change (cokernel.π p).hom (p.hom ((7, 0) : X)) = 0 at h
  exact h

example : (kernel.ι p).hom (comparison.hom.hom survivor) = ((0, 7) : X) :=
  survivor_inclusion

example : survivor ≠ 0 := by
  intro h
  have hv := congrArg (fun z : cokernel (C := ModuleCat.{0} ℤ) p =>
    ((kernel.ι p).hom (comparison.hom.hom z)).2) h
  simp only [map_zero] at hv
  change ((kernel.ι p).hom kernelSurvivor).2 = 0 at hv
  rw [survivor_inclusion] at hv
  norm_num at hv

example : comparison.inv.hom kernelSurvivor = survivor :=
  ModuleCat.inv_hom_apply comparison survivor

example : (kernel.ι p).hom (kernelMap.hom kernelSurvivor) = ((0, 21) : X) :=
  mapped_survivor

example : kernelMap.hom kernelSurvivor ≠ 0 := by
  intro h
  have hv := congrArg (fun z : kernel (C := ModuleCat.{0} ℤ) p => ((kernel.ι p).hom z).2) h
  simp only [map_zero] at hv
  rw [mapped_survivor] at hv
  change (21 : ℤ) = 0 at hv
  norm_num at hv

end MathlibExtTest.SplitProjectorClients
