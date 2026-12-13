/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitComparisonKernelCokernel
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A filtered R0-colimit comparison kernel ghost

The tail modules over ZMod2 eventually kill each finitely supported vector.
Their Hom values from the countably generated free module retain the original
diagonal at every stage. Native filtered-colimit equality proves its source
class nonzero. The original R0 unit carries that SAME class into the comparison
kernel, and the native comparison-unit equation sends it to zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.FilteredFreeHomColimitKernelGhost

abbrev R := ZMod 2
abbrev C := ModuleCat.{0} R
abbrev M : C := ModuleCat.of R R
abbrev W : C := ModuleCat.of R (ℕ →₀ R)
abbrev F : C ⥤ C := ihom W
abbrev tailIndex (i : ℕ) := {r : ℕ // i ≤ r}
abbrev tailModule (i : ℕ) : C := ModuleCat.of R (tailIndex i →₀ R)

local instance : F.Additive := by
  change ((linearCoyoneda R C).obj (Opposite.op W)).Additive
  infer_instance
local instance : PreservesFiniteLimits F := by infer_instance

/-- A scalar creates the surviving coordinate when that index lies in the tail. -/
def tailBasis (i r : ℕ) : R →ₗ[R] tailModule i :=
  if h : i ≤ r then Finsupp.lsingle ⟨r, h⟩ else 0

/-- The actual transition projects away all coordinates below the new stage. -/
def transition (i j : ℕ) : tailModule i ⟶ tailModule j :=
  ModuleCat.ofHom (Finsupp.lsum R fun r : tailIndex i => tailBasis j r.val)

theorem transition_id (i : ℕ) : transition i i = 𝟙 (tailModule i) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro r a
  simp [transition, tailBasis, Finsupp.lsum_single, r.property]

theorem transition_comp (i j k : ℕ) (hjk : j ≤ k) :
    transition i j ≫ transition j k = transition i k := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro r a
  by_cases hk : k ≤ r.val
  · have hj : j ≤ r.val := hjk.trans hk
    simp [transition, tailBasis, Finsupp.lsum_single, hk, hj]
  · by_cases hj : j ≤ r.val <;>
      simp [transition, tailBasis, Finsupp.lsum_single, hk, hj]

/-- The genuine filtered input diagram consists of those actual tail projections. -/
def X : ℕ ⥤ C where
  obj := tailModule
  map {i j} _ := transition i j
  map_id i := transition_id i
  map_comp {i j k} _ g := (transition_comp i j k (leOfHom g)).symm

/-- The original diagonal at stage zero uses the free-module basis maps. -/
def diagonal : W ⟶ X.obj 0 :=
  ModuleCat.ofHom (Finsupp.lsum R fun r : ℕ => tailBasis 0 r)

/-- The original Hom-colimit class is formed before any R0 comparison or decoder. -/
def sourceClass : colimit (X ⋙ F) := colimit.ι (X ⋙ F) 0 diagonal

/-- The original native unit map acts on that same colimit class. -/
def ghostClass : colimit (X ⋙ F.rightDerived 0) :=
  colim.map (whiskerLeft X F.toRightDerivedZero) sourceClass

/-- Every input vector is eventually killed, by its ACTUAL finite support. -/
theorem eventually_killed (i : ℕ) (v : X.obj i) :
    ∃ (j : ℕ) (h : i ≤ j), X.map (homOfLE h) v = 0 := by
  let b := v.support.sup (fun r : tailIndex i => r.val)
  let j := max i (b + 1)
  have hij : i ≤ j := le_max_left _ _
  refine ⟨j, hij, ?_⟩
  change (Finsupp.lsum R fun r : tailIndex i => tailBasis j r.val) v = 0
  change v.sum (fun r a => tailBasis j r.val a) = 0
  apply Finset.sum_eq_zero
  intro r hr
  have hb : r.val ≤ b := Finset.le_sup hr
  have hjb : b + 1 ≤ j := le_max_right _ _
  have hn : ¬ j ≤ r.val := by omega
  simp [tailBasis, hn]

/-- The native input colimit injection is zero, using its original cocone equation. -/
theorem inputInjection_zero (i : ℕ) : colimit.ι X i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨j, h, hv⟩ := eventually_killed i v
  have hc := congrArg (fun f : X.obj i ⟶ colimit X => f v) (colimit.w X (homOfLE h))
  change colimit.ι X j (X.map (homOfLE h) v) = colimit.ι X i v at hc
  calc
    _ = colimit.ι X j (X.map (homOfLE h) v) := hc.symm
    _ = colimit.ι X j 0 := congrArg (colimit.ι X j) hv
    _ = 0 := (colimit.ι X j).hom.map_zero

/-- The actual input colimit is zero by its native universal property. -/
theorem inputColimit_isZero : IsZero (colimit X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext
  intro i
  rw [Category.comp_id, inputInjection_zero, comp_zero]

/-- At EVERY stage j the original diagonal still carries basis j to coordinate j with value one. -/
theorem diagonal_transition_value (j : ℕ) :
    (diagonal ≫ transition 0 j) (Finsupp.single j 1) ⟨j, le_rfl⟩ = (1 : R) := by
  change (Finsupp.lsum R (fun r : tailIndex 0 => tailBasis j r.val))
    ((Finsupp.lsum R (fun r : ℕ => tailBasis 0 r)) (Finsupp.single j 1)) ⟨j, le_rfl⟩ = 1
  simp [tailBasis, Finsupp.lsum_single]

theorem diagonal_transition_ne_zero (j : ℕ) : diagonal ≫ transition 0 j ≠ 0 := by
  intro h
  have he := congrArg (fun f : W ⟶ tailModule j =>
    f (Finsupp.single j 1) ⟨j, le_rfl⟩) h
  have hz : (0 : W ⟶ tailModule j) (Finsupp.single j 1) ⟨j, le_rfl⟩ = 0 := rfl
  exact (one_ne_zero : (1 : R) ≠ 0) ((diagonal_transition_value j).symm.trans (he.trans hz))

/-- The native internal Hom transition retains the same original surviving diagonal. -/
theorem originalHom_survives {j : ℕ} (f : (0 : ℕ) ⟶ j) : F.map (X.map f) diagonal ≠ 0 := by
  rw [ModuleCat.ihom_map_apply]
  exact diagonal_transition_ne_zero j

/-- Native module filtered-colimit equality forces a zero representative to vanish at a stage. -/
theorem sourceClass_ne_zero : sourceClass ≠ 0 := by
  intro h
  have hrep : colimit.ι (X ⋙ F) 0 diagonal = colimit.ι (X ⋙ F) 0 0 :=
    h.trans ((colimit.ι (X ⋙ F) 0).hom.map_zero).symm
  obtain ⟨j, f, g, he⟩ := Concrete.colimit_exists_of_rep_eq (X ⋙ F) diagonal 0 hrep
  change F.map (X.map f) diagonal = F.map (X.map g) 0 at he
  have hg : F.map (X.map g) (0 : F.obj (X.obj 0)) = 0 :=
    (F.map (X.map g)).hom.map_zero
  exact originalHom_survives f (he.trans hg)

/-- Native R0 left exactness makes only the ORIGINAL unit diagram an Iso. -/
def sourceUnitIso : colimit (X ⋙ F) ≅ colimit (X ⋙ F.rightDerived 0) :=
  colim.mapIso (isoWhiskerLeft X F.rightDerivedZeroIsoSelf.symm)

/-- The prescribed ghost remains nonzero through that earned original-unit Iso. -/
theorem ghostClass_ne_zero : ghostClass ≠ 0 := by
  intro h
  have he := congrArg sourceUnitIso.inv h
  change sourceUnitIso.inv (sourceUnitIso.hom sourceClass) = sourceUnitIso.inv 0 at he
  have hz : sourceUnitIso.inv 0 = 0 := sourceUnitIso.inv.hom.map_zero
  rw [ModuleCat.inv_hom_apply, hz] at he
  exact sourceClass_ne_zero he

abbrev comparison := (F.rightDerivedColimitComparison 0).app X

/-- The SAME191 original-unit equation sends the prescribed ghost to zero. -/
theorem ghostClass_maps_zero : comparison ghostClass = 0 := by
  change (colim.map (whiskerLeft X F.toRightDerivedZero) ≫ comparison) sourceClass = 0
  rw [F.rightDerivedColimitComparison_original_unit X]
  change (colimit.ι (X ⋙ F) 0 ≫
    (colimit.post X F ≫ F.toRightDerivedZero.app (colimit X)))
    diagonal = 0
  rw [← Category.assoc, colimit.ι_post, inputInjection_zero, F.map_zero, zero_comp]

/-- The actual scalar map generated by the prescribed original ghost. -/
def ghostScalar : M ⟶ colimit (X ⋙ F.rightDerived 0) :=
  ModuleCat.ofHom
    { toFun := fun r => r • ghostClass
      map_add' := by intros; exact add_smul _ _ _
      map_smul' := by intros; exact mul_smul _ _ _ }

theorem ghostScalar_comparison_zero : ghostScalar ≫ comparison = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change comparison.hom (r • ghostClass) = 0
  rw [map_smul, ghostClass_maps_zero, smul_zero]

/-- Native kernel lift forms the ACTUAL published comparison-kernel class
from the original ghost. -/
def kernelClass : (F.rightDerivedColimitComparisonKernel 0).obj X :=
  kernel.lift comparison ghostScalar ghostScalar_comparison_zero (1 : R)

theorem kernelClass_inclusion : kernel.ι comparison kernelClass = ghostClass := by
  change (kernel.lift comparison ghostScalar ghostScalar_comparison_zero ≫
    kernel.ι comparison) (1 : R) = ghostClass
  calc
    _ = ghostScalar (1 : R) := congrArg (fun f : M ⟶ colimit (X ⋙ F.rightDerived 0) =>
      f (1 : R)) (kernel.lift_ι comparison ghostScalar ghostScalar_comparison_zero)
    _ = ghostClass := one_smul R ghostClass

/-- The native actual kernel contains a nonzero original R0-unit colimit class. -/
theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  apply ghostClass_ne_zero
  calc
    ghostClass = kernel.ι comparison kernelClass := kernelClass_inclusion.symm
    _ = kernel.ι comparison 0 := congrArg (kernel.ι comparison) h
    _ = 0 := (kernel.ι comparison).hom.map_zero

/-- The genuine filtered canonical comparison need not be mono. -/
theorem comparison_not_mono : ¬ Mono comparison := by
  intro h
  letI : Mono comparison := h
  have he := kernelClass_inclusion
  rw [kernel.ι_of_mono] at he
  exact ghostClass_ne_zero he.symm

theorem comparison_not_isIso : ¬ IsIso comparison := by
  intro h
  letI : IsIso comparison := h
  exact comparison_not_mono (by infer_instance)

example : IsZero (colimit X) ∧ kernelClass ≠ 0 := ⟨inputColimit_isZero, kernelClass_ne_zero⟩
example : comparison ghostClass = 0 ∧ ghostClass ≠ 0 := ⟨ghostClass_maps_zero, ghostClass_ne_zero⟩
example : ¬ Mono comparison ∧ ¬ IsIso comparison := ⟨comparison_not_mono, comparison_not_isIso⟩

end MathlibExtTest.FilteredFreeHomColimitKernelGhost
