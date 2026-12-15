/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleAdjacentProjection
public import Mathlib.CategoryTheory.Abelian.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# The actual kernel of the adjacent near-cycle projection

The next-offset adjacent inclusion is the kernel of the original map to
adjacent quotient cycles. Native monomorphism lifts retain both the degree
element and its later differential witness. The resulting kernel and
cokernel comparisons identify the adjacent tower's cokernel with the
actual cycle image, without an expected kernel or image isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.AdjacentProjection

variable {C : Type u} [Category.{v} C] [Abelian C]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p : ℤ) (r : ℕ) (n : ℤ)

/-- The actual adjacent inclusion is killed by the adjacent quotient-cycle projection. -/
@[reassoc]
theorem adjacentStep_cyclesMap_eq_zero :
    adjacentStep F p r n ≫ cyclesMap F p (r + 1) n (by omega) = 0 := by
  apply (cancel_mono ((QuotientModel.complex F p 1).iCycles n)).1
  simp only [Category.assoc, cyclesMap_i, adjacentStep_ι_assoc,
    QuotientModel.projection_f, cokernel.condition_assoc, comp_zero, zero_comp]

variable [Mono ((inclusion F p (p + 1) (by omega)).f n)]
    [Mono ((inclusion F p (p + 1) (by omega)).f (n + 1))]
    [Mono ((inclusion F p (p + 1 + (r : ℤ)) (by omega)).f (n + 1))]

/-- A near cycle killed by the adjacent projection lifts through the ORIGINAL next piece. -/
theorem exists_adjacentStep_lift {W : C}
    (z : W ⟶ nearCycles F p (r + 1) n)
    (hz : z ≫ cyclesMap F p (r + 1) n (by omega) = 0) :
    ∃ l : W ⟶ nearCycles F (p + 1) r n, l ≫ adjacentStep F p r n = z := by
  let a := z ≫ CochainComplex.DecreasingDiagram.ι F p (r + 1) n
  let ib := (inclusion F p (p + 1) (by omega)).f n
  have hπ : a ≫ cokernel.π ib = 0 := by
    have h := congrArg (fun t => t ≫ (QuotientModel.complex F p 1).iCycles n) hz
    simp only [Category.assoc, cyclesMap_i, zero_comp] at h
    apply (cancel_mono (QuotientModel.complexXIso F p 1 n).inv).1
    rw [zero_comp]
    simpa only [a, ib, QuotientModel.projection_f, Category.assoc] using h
  let b := Abelian.monoLift ib a hπ
  have hb : b ≫ ib = a := Abelian.monoLift_comp ib a hπ
  let c : ℤ := p + 1 + (r : ℤ)
  let il := (inclusion F p c (by dsimp only [c]; omega)).f (n + 1)
  have htest : (a ≫ (F.obj (op p)).d n (n + 1)) ≫ cokernel.π il = 0 := by
    have h := congrArg (fun t => z ≫ t) (ι_d_π F p (r + 1) n)
    simpa only [a, il, c, Category.assoc, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm, add_left_comm, comp_zero] using h
  let w := Abelian.monoLift il (a ≫ (F.obj (op p)).d n (n + 1)) htest
  have hw : w ≫ il = a ≫ (F.obj (op p)).d n (n + 1) :=
    Abelian.monoLift_comp il (a ≫ (F.obj (op p)).d n (n + 1)) htest
  have hinc : (inclusion F (p + 1) c (by dsimp only [c]; omega)).f (n + 1) ≫
      (inclusion F p (p + 1) (by omega)).f (n + 1) = il := by
    simpa only [il, HomologicalComplex.comp_f] using HomologicalComplex.congr_hom
      (inclusion_comp F p (p + 1) c (by omega) (by dsimp only [c]; omega)) (n + 1)
  have hd : b ≫ (F.obj (op (p + 1))).d n (n + 1) =
      w ≫ (inclusion F (p + 1) c (by dsimp only [c]; omega)).f (n + 1) := by
    apply (cancel_mono ((inclusion F p (p + 1) (by omega)).f (n + 1))).1
    calc
      (b ≫ (F.obj (op (p + 1))).d n (n + 1)) ≫
          (inclusion F p (p + 1) (by omega)).f (n + 1) =
          (b ≫ ib) ≫ (F.obj (op p)).d n (n + 1) := by
        rw [Category.assoc, ← (inclusion F p (p + 1) (by omega)).comm n (n + 1),
          ← Category.assoc]
      _ = a ≫ (F.obj (op p)).d n (n + 1) := by rw [hb]
      _ = w ≫ il := hw.symm
      _ = (w ≫ (inclusion F (p + 1) c (by dsimp only [c]; omega)).f (n + 1)) ≫
          (inclusion F p (p + 1) (by omega)).f (n + 1) := by
        rw [Category.assoc, hinc]
  have hbtest : b ≫ nearCycleTest F (p + 1) r n = 0 := by
    dsimp only [nearCycleTest]
    rw [← Category.assoc, hd, Category.assoc, cokernel.condition, comp_zero]
  let l := CochainComplex.DecreasingDiagram.lift F (p + 1) r n b hbtest
  refine ⟨l, ?_⟩
  apply (cancel_mono (CochainComplex.DecreasingDiagram.ι F p (r + 1) n)).1
  rw [Category.assoc, adjacentStep_ι, ← Category.assoc]
  change (l ≫ CochainComplex.DecreasingDiagram.ι F (p + 1) r n) ≫ ib = a
  simpa only [l, lift_ι] using hb

/-- The original adjacent inclusion is a native kernel, from actual lifted witnesses. -/
def adjacentStepIsKernel :
    IsLimit (KernelFork.ofι (adjacentStep F p r n)
      (adjacentStep_cyclesMap_eq_zero F p r n)) := by
  haveI : Mono (adjacentStep F p r n) :=
    map_mono_of_mono_inclusion F p (p + 1) (r + 1) r (by omega) (by omega) n inferInstance
  exact KernelFork.IsLimit.ofι' _ _ (fun {W} z hz =>
    ⟨Classical.choose (exists_adjacentStep_lift F p r n z hz),
      Classical.choose_spec (exists_adjacentStep_lift F p r n z hz)⟩)

/-- The actual earlier near cycles identify with the kernel of the adjacent projection. -/
def adjacentStepKernelIso :
    nearCycles F (p + 1) r n ≅ kernel (cyclesMap F p (r + 1) n (by omega)) :=
  IsLimit.conePointUniqueUpToIso (adjacentStepIsKernel F p r n)
    (kernelIsKernel (cyclesMap F p (r + 1) n (by omega)))

/-- The kernel comparison retains precisely the original adjacent step. -/
@[reassoc]
theorem adjacentStepKernelIso_hom_ι :
    (adjacentStepKernelIso F p r n).hom ≫
      kernel.ι (cyclesMap F p (r + 1) n (by omega)) = adjacentStep F p r n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (adjacentStepIsKernel F p r n)
    (kernelIsKernel (cyclesMap F p (r + 1) n (by omega))) WalkingParallelPair.zero

/-- The adjacent cokernel is the ACTUAL image in adjacent quotient cycles. -/
def adjacentStepCokernelImageIso :
    cokernel (adjacentStep F p r n) ≅ image (cyclesMap F p (r + 1) n (by omega)) :=
  cokernel.mapIso (adjacentStep F p r n)
    (kernel.ι (cyclesMap F p (r + 1) n (by omega)))
    (adjacentStepKernelIso F p r n) (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.comp_id, adjacentStepKernelIso_hom_ι]) ≪≫
    Abelian.coimageIsoImage' (cyclesMap F p (r + 1) n (by omega))

/-- The cokernel-image comparison is characterized by the original cycle projection. -/
@[reassoc]
theorem adjacentStepCokernelImageIso_π_ι :
    cokernel.π (adjacentStep F p r n) ≫ (adjacentStepCokernelImageIso F p r n).hom ≫
      image.ι (cyclesMap F p (r + 1) n (by omega)) = cyclesMap F p (r + 1) n (by omega) := by
  simp only [adjacentStepCokernelImageIso, Iso.trans_hom, Category.assoc,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
    Iso.refl_hom, Category.id_comp, Abelian.coimageIsoImage'_hom, image.fac]

end CochainComplex.DecreasingDiagram.AdjacentProjection
