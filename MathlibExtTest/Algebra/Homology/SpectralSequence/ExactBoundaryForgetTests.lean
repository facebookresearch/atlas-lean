/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ExactBoundarySnake
public import MathlibExtTest.Algebra.Homology.SpectralSequence.BoundarySnakeScalarTests
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Forgetting integer coefficients in the finite boundary snake diagram

The exact forgetful functor from integer modules to additive groups carries
the original finite quotient through its kernel-cokernel comparison. The
class of four stays nonzero; scalar two annihilates it, while scalar three
retains the same quotient readout.

The mapped short exact boundary diagram has its own canonical connecting
map. The preserved-kernel chart carries the original nonzero kernel class
to that diagram, and the exact coefficient formula computes its connecting
value from the original boundary-cokernel class.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ExactBoundaryForget

open CategoryTheory Limits CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger
open MathlibExtTest.PositiveStageCoefficient
open MathlibExtTest.BoundarySnakeScalar

local notation "F" => forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "s1" => initialPageStage S (0, 0) 1
local notation "q" c => positiveStageKernelQuotientMap (scalarHom c) (0, 0) 0
local notation "b2" => positiveStageBoundaryKernelMap (scalarHom 2) (0, 0) 0
local notation "χ" => exactKernelQuotientIso F s1.proj
local notation "κ2" => PreservesKernel.iso F (q 2)
local notation "β2" => PreservesCokernel.iso F b2
local notation "δ2" => positiveBoundaryConnecting (scalarHom 2) (0, 0) 0
local notation "δF2" => positiveBoundaryMappedConnecting F (scalarHom 2) (0, 0) 0

/-- The class is carried through the actual additive-category kernel-quotient chart. -/
def forgottenClass (c : ℤ) : cokernel (kernel.ι (F.map s1.proj)) := χ.hom (finiteClass c)

def forgottenRead (x : cokernel (kernel.ι (F.map s1.proj))) : ZMod 8 :=
  readFinite (χ.inv x)

theorem forgottenClass_inverse (c : ℤ) : χ.inv (forgottenClass c) = finiteClass c := by
  change (χ.hom ≫ χ.inv) (finiteClass c) = finiteClass c
  rw [Iso.hom_inv_id]

theorem forgottenClass_projection (c : ℤ) :
    cokernel.π (kernel.ι (F.map s1.proj)) (stageValue c) = forgottenClass c := by
  have h := congrArg (fun f => f (stageValue c)) (exactKernelQuotientIso_π_hom F s1.proj)
  simpa only [AddCommGrpCat.comp_apply, ModuleCat.forget₂_map, forgottenClass, finiteClass]
    using h.symm

theorem forgottenClass_read (c : ℤ) : forgottenRead (forgottenClass c) = (c : ZMod 8) := by
  rw [forgottenRead, forgottenClass_inverse]
  exact finiteClass_read c

theorem forgottenClass_four_ne_zero : forgottenClass 4 ≠ 0 := by
  intro h
  apply class_four_ne_zero
  have h' := congrArg χ.inv h
  rw [forgottenClass_inverse, χ.inv.hom.map_zero] at h'
  exact h'

local notation "m" d => (initialPageStageMap (scalarHom d) (0, 0) 1).hom
local notation "n" d => ((scalarHom d).hom 3 (by omega)).f (0, 0)

theorem stage_square (d : ℤ) : s1.proj ≫ n d = m d ≫ s1.proj :=
  (initialPageStageMap_proj (scalarHom d) (0, 0) 1).symm

/-- The additive finite-quotient map is the native coimage map of the mapped stage square. -/
def forgottenScalarMap (d : ℤ) : cokernel (kernel.ι (F.map s1.proj)) ⟶
    cokernel (kernel.ι (F.map s1.proj)) :=
  Abelian.coim.map (Arrow.homMk (F.map (m d)) (F.map (n d))
    (by rw [← F.map_comp, ← F.map_comp, stage_square]))

theorem forgottenScalar_transport (d : ℤ) : F.map (q d) ≫ χ.hom =
    χ.hom ≫ forgottenScalarMap d := by
  change F.map (Abelian.coim.map (Arrow.homMk (m d) (n d) (stage_square d).symm)) ≫
      χ.hom = χ.hom ≫ forgottenScalarMap d
  exact exactKernelQuotientIso_naturality F s1.proj s1.proj (m d) (n d) (stage_square d)

theorem forgottenScalar_class (d c : ℤ) :
    forgottenScalarMap d (forgottenClass c) = χ.hom (q d (finiteClass c)) := by
  have h := congrArg (fun f => f (finiteClass c)) (forgottenScalar_transport d)
  simpa only [AddCommGrpCat.comp_apply, ModuleCat.forget₂_map, forgottenClass] using h.symm

theorem forgottenScalar_read (d c : ℤ) :
    forgottenRead (forgottenScalarMap d (forgottenClass c)) = ((d * c : ℤ) : ZMod 8) := by
  rw [forgottenRead, forgottenScalar_class]
  change readFinite ((χ.hom ≫ χ.inv) (q d (finiteClass c))) = _
  rw [Iso.hom_inv_id]
  exact mapped_class_read d c

theorem forgottenScalar_two_four_zero : forgottenScalarMap 2 (forgottenClass 4) = 0 := by
  rw [forgottenScalar_class, scalar_two_class_four_zero]
  exact χ.hom.hom.map_zero

/-- The kernel class belongs to the kernel of the actual mapped scalar-two quotient morphism. -/
def forgottenKernelFour : kernel (F.map (q 2)) := κ2.hom kernelValue

theorem forgottenKernelFour_ne_zero : forgottenKernelFour ≠ 0 := by
  intro h
  apply kernelValue_ne_zero
  have h' := congrArg κ2.inv h
  change (κ2.hom ≫ κ2.inv) kernelValue = κ2.inv 0 at h'
  rw [Iso.hom_inv_id, κ2.inv.hom.map_zero] at h'
  exact h'

/-- The mapped connecting value uses the original scalar-two kernel and boundary witness. -/
theorem forgotten_connecting_value : δF2 forgottenKernelFour = β2.hom (δ2 kernelValue) := by
  have h := congrArg (fun f => f kernelValue)
    (positiveBoundaryConnecting_map_forward F (scalarHom 2) (0, 0) 0)
  simpa only [AddCommGrpCat.comp_apply, ModuleCat.forget₂_map, forgottenKernelFour] using h.symm

theorem forgotten_connecting_value_zero : δF2 forgottenKernelFour = 0 := by
  rw [forgotten_connecting_value, connecting_original_value_zero]
  exact β2.hom.hom.map_zero

theorem forgotten_connecting_not_mono : ¬ Mono δF2 := by
  intro h
  apply forgottenKernelFour_ne_zero
  apply (AddCommGrpCat.mono_iff_injective δF2).mp h
  rw [forgotten_connecting_value_zero, δF2.hom.map_zero]

example : forgottenClass 4 ≠ 0 := forgottenClass_four_ne_zero
example : forgottenRead (forgottenClass 4) = 4 := forgottenClass_read 4
example : forgottenRead (forgottenScalarMap 2 (forgottenClass 1)) = 2 := by
  simpa using forgottenScalar_read 2 1
example : forgottenRead (forgottenScalarMap 3 (forgottenClass 1)) = 3 := by
  simpa using forgottenScalar_read 3 1
example : forgottenScalarMap 2 (forgottenClass 4) = 0 := forgottenScalar_two_four_zero
example : δF2 forgottenKernelFour = 0 ∧ ¬ Mono δF2 :=
  ⟨forgotten_connecting_value_zero, forgotten_connecting_not_mono⟩

end MathlibExtTest.ExactBoundaryForget
