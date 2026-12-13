/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialSupportMorphism
public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import MathlibExtTest.Algebra.Homology.SpectralSequence.ProductCancellationIntegerTests
public import Mathlib.Tactic.NormNum

/-!
# A noninvertible full coefficient map on the actual initial finite quotient

In the integer product-cancellation sequence with incoming module ℤ/8,
the initial vector supported at coordinate zero with value four is nonzero.
Its actual finite kernel-cokernel class is killed by the existing full scalar
morphism two. The native quotient functor detects noninvertibility of that
full morphism, and the existing opposite equivalence retains the result.
Initial lower support remains at the same coordinates after op.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.InitialMorphismCoefficient

open CategoryTheory Limits HomologicalComplex CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger (scalarHom scalarHom_apply)

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K" => S.page 2 le_rfl
local notation "χ" => initialPageStageKernelQuotientIso S (0, 0) 0

def rawFour : K.X (0, 0) := topGenerator ℤ ℤ (ZMod 8) 0 0 0 (Pi.single 0 4)

def classFour : cokernel (kernel.ι (initialPageStage S (0, 0) 0).proj) := χ.inv rawFour

def readInitial (x : K.X (0, 0)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 0 0 0 from x).1 (PLift.up (by omega)) (PLift.up rfl) 0

theorem classFour_forward : χ.hom classFour = rawFour := by
  change (χ.inv ≫ χ.hom) rawFour = rawFour
  rw [Iso.inv_hom_id]

theorem classFour_ne_zero : classFour ≠ 0 := by
  intro h
  have e : readInitial (χ.hom classFour) = 4 := by
    rw [classFour_forward]
    simp [readInitial, rawFour, topGenerator]
  rw [h] at e
  norm_num [readInitial] at e

theorem rawFour_two : (2 : ℤ) • rawFour = 0 := by
  have h : (2 : ℤ) • (Pi.single 0 (4 : ZMod 8) : ℕ → ZMod 8) = 0 := by
    funext j
    by_cases hj : j = 0
    · subst j
      norm_num [zsmul_eq_mul]
    · simp [hj]
  rw [rawFour, ← (topGenerator ℤ ℤ (ZMod 8) 0 0 0).map_smul, h, map_zero]

/-- The native finite quotient map carries the original nonzero class to zero. -/
theorem coefficientTwo_classFour_zero : initialKernelQuotientMap (scalarHom 2) (0, 0) classFour = 0 := by
  apply (ModuleCat.mono_iff_injective χ.hom).mp inferInstance
  change χ.hom.hom (initialKernelQuotientMap (scalarHom 2) (0, 0) classFour) = χ.hom.hom 0
  rw [χ.hom.hom.map_zero]
  have h := congrArg (fun f => f classFour) (initialKernelQuotientMap_chart (scalarHom 2) (0, 0))
  simp only [ModuleCat.comp_apply] at h
  rw [classFour_forward, scalarHom_apply] at h
  exact h.trans rawFour_two

theorem coefficientTwo_finiteMap_not_mono : ¬ Mono (initialKernelQuotientMap (scalarHom 2) (0, 0)) := by
  intro h
  apply classFour_ne_zero
  apply (ModuleCat.mono_iff_injective (initialKernelQuotientMap (scalarHom 2) (0, 0))).mp h
  change (initialKernelQuotientMap (scalarHom 2) (0, 0)).hom classFour =
    (initialKernelQuotientMap (scalarHom 2) (0, 0)).hom 0
  rw [(initialKernelQuotientMap (scalarHom 2) (0, 0)).hom.map_zero]
  exact coefficientTwo_classFour_zero

/-- Functoriality, rather than a supplied reflection certificate, detects the full nonisomorphism. -/
theorem coefficientTwo_not_isIso : ¬ IsIso (scalarHom 2) := by
  intro h
  letI := h
  have hq : IsIso (initialKernelQuotientMap (scalarHom 2) (0, 0)) := by
    change IsIso ((initialKernelQuotientFunctor (ModuleCat ℤ)
      (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 (0, 0)).map (scalarHom 2))
    infer_instance
  letI := hq
  exact coefficientTwo_finiteMap_not_mono inferInstance

theorem initial_support : InitialLowerSupport S 0 := by
  intro p q hp
  have hz : IsZero (ModuleCat.of ℤ (Cell ℤ (ZMod 8) 0 p q)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cell_eq_zero_of_fst_neg ℤ (ZMod 8) 0 p q hp x
  exact hz.of_iso (sequencePageTwoIso ℤ ℤ (ZMod 8) p q)

example : InitialLowerSupport S.op 0 := (initialLowerSupport_op_iff S 0).2 initial_support

example : ¬ IsIso (opMap (scalarHom 2)) := by
  rw [isIso_opMap_iff]
  exact coefficientTwo_not_isIso

example : ((scalarHom 2).hom 2 le_rfl).f (-1, 0) = 0 :=
  initialMap_eq_zero_below (scalarHom 2) 0 initial_support (-1) 0 (by omega)

end MathlibExtTest.InitialMorphismCoefficient
