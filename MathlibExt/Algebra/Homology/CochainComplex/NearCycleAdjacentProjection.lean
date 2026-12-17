/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleQuotientComplex
meta import Lean.Elab.Tactic.Omega

/-!
# Adjacent projections and first boundaries of finite near-cycles

A near-cycle at any positive offset projects to cycles of the actual
adjacent quotient. The projection is compatible with offset transitions.
Every adjacent first boundary has an original cochain lift, so the kernel
of the adjacent homology projection is contained in the near-cycle image.
The containment is derived from the native quotient and homology universal
properties; it is not a new hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.AdjacentProjection

variable {C : Type u} [Category.{v} C] [Abelian C]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- A positive-offset near-cycle projects to the actual adjacent quotient cycles. -/
def cyclesMap (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    nearCycles F p r n ⟶ (QuotientModel.complex F p 1).cycles n := by
  let Q := QuotientModel.complex F p 1
  let π := QuotientModel.projection F p 1
  refine Q.liftCycles (CochainComplex.DecreasingDiagram.ι F p r n ≫ π.f n)
    (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) ?_
  have hπ : cokernel.π ((inclusion F p (p + 1) (by omega)).f (n + 1)) =
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) ≫
        quotientMap F p p 1 r le_rfl (by omega) (n + 1) := by
    have h := (quotientMap_π F p p 1 r le_rfl (by omega) (n + 1)).symm
    simp only [Nat.cast_one, inclusion_self, HomologicalComplex.id_f,
      Category.id_comp] at h
    exact h
  calc
    (CochainComplex.DecreasingDiagram.ι F p r n ≫ π.f n) ≫ Q.d n (n + 1) =
        (CochainComplex.DecreasingDiagram.ι F p r n ≫
          (F.obj (op p)).d n (n + 1)) ≫ π.f (n + 1) := by
      rw [Category.assoc, π.comm, ← Category.assoc]
    _ = (CochainComplex.DecreasingDiagram.ι F p r n ≫
        (F.obj (op p)).d n (n + 1) ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))) ≫
          (quotientMap F p p 1 r le_rfl (by omega) (n + 1) ≫
            (QuotientModel.complexXIso F p 1 (n + 1)).inv) := by
      dsimp only [π]
      simp only [QuotientModel.projection_f, Category.assoc]
      have hπ' : cokernel.π
          ((inclusion F p (p + ((1 : ℕ) : ℤ)) (by omega)).f (n + 1)) =
          cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) ≫
            quotientMap F p p 1 r le_rfl (by omega) (n + 1) := by
        simpa only [Nat.cast_one] using hπ
      simpa only [Category.assoc] using
        congrArg (fun f => CochainComplex.DecreasingDiagram.ι F p r n ≫
          (F.obj (op p)).d n (n + 1) ≫ f ≫
            (QuotientModel.complexXIso F p 1 (n + 1)).inv) hπ'
    _ = 0 := by rw [ι_d_π, zero_comp]

/-- The adjacent cycles map retains the original near-cycle and quotient projections. -/
@[reassoc]
theorem cyclesMap_i (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    cyclesMap F p r n hr ≫ (QuotientModel.complex F p 1).iCycles n =
      CochainComplex.DecreasingDiagram.ι F p r n ≫ (QuotientModel.projection F p 1).f n := by
  simp only [cyclesMap, HomologicalComplex.liftCycles_i]

/-- At offset one the adjacent map is the original quotient-cycle projection. -/
theorem cyclesMap_one (p n : ℤ) :
    cyclesMap F p 1 n le_rfl = QuotientModel.cyclesMap F p 1 n := by
  apply (cancel_mono ((QuotientModel.complex F p 1).iCycles n)).1
  rw [cyclesMap_i, QuotientModel.cyclesMap_i]

/-- Adjacent cycle projections commute with the actual raw offset transitions. -/
@[reassoc]
theorem cyclesMap_transition (p : ℤ) (r s : ℕ) (n : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r ≤ s) :
    CochainComplex.DecreasingDiagram.map F p p r s le_rfl (by omega) n ≫
        cyclesMap F p r n hr = cyclesMap F p s n hs := by
  apply (cancel_mono ((QuotientModel.complex F p 1).iCycles n)).1
  simp only [Category.assoc, cyclesMap_i, CochainComplex.DecreasingDiagram.map_ι_assoc,
    inclusion_self, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

/-- This is the actual adjacent homology projection before any page comparison. -/
abbrev homologyProjection (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    nearCycles F p r n ⟶ (QuotientModel.complex F p 1).homology n :=
  cyclesMap F p r n hr ≫ (QuotientModel.complex F p 1).homologyπ n

/-- Actual offset transitions preserve the adjacent homology map. -/
@[reassoc]
theorem homologyProjection_transition (p : ℤ) (r s : ℕ) (n : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r ≤ s) :
    CochainComplex.DecreasingDiagram.map F p p r s le_rfl (by omega) n ≫
        homologyProjection F p r n hr = homologyProjection F p s n hs := by
  simp only [homologyProjection, ← Category.assoc, cyclesMap_transition F p r s n hr hs hrs]

/-- The actual finite cochain quotient projects to the adjacent quotient. -/
def complexMap (p : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    QuotientModel.complex F p r ⟶ QuotientModel.complex F p 1 :=
  cokernel.map (inclusion F p (p + (r : ℤ)) (by omega))
    (inclusion F p (p + 1) (by omega))
    (inclusion F (p + 1) (p + (r : ℤ)) (by omega)) (𝟙 _) (by
      rw [Category.comp_id, inclusion_comp])

/-- The cochain comparison retains the original quotient projections. -/
@[reassoc]
theorem projection_complexMap (p : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    QuotientModel.projection F p r ≫ complexMap F p r hr =
      QuotientModel.projection F p 1 := by
  simp only [complexMap, QuotientModel.projection, Nat.cast_one]
  rw [cokernel.map, cokernel.π_desc, Category.id_comp]
  simp only [Nat.cast_one]

/-- The same cochain projection square holds at every degree. -/
@[reassoc]
theorem projection_complexMap_f (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    (QuotientModel.projection F p r).f n ≫ (complexMap F p r hr).f n =
      (QuotientModel.projection F p 1).f n :=
  HomologicalComplex.congr_hom (projection_complexMap F p r hr) n

/-- The finite quotient-cycle map reaches the same original adjacent cycles. -/
@[reassoc]
theorem quotientCyclesMap_complexMap (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    QuotientModel.cyclesMap F p r n ≫ HomologicalComplex.cyclesMap (complexMap F p r hr) n =
      cyclesMap F p r n hr := by
  apply (cancel_mono ((QuotientModel.complex F p 1).iCycles n)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    QuotientModel.cyclesMap_i_assoc, projection_complexMap_f F p r n hr,
    cyclesMap_i F p r n hr]

/-- The actual finite quotient-homology map reaches the original adjacent homology projection. -/
@[reassoc]
theorem quotientHomologyProjection_complexMap (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    QuotientModel.homologyProjection F p r n ≫ homologyMap (complexMap F p r hr) n =
      homologyProjection F p r n hr := by
  dsimp only [QuotientModel.homologyProjection, homologyProjection]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, quotientCyclesMap_complexMap F p r n hr]

/-- Original witnessed cycles have the same adjacent homology projection. -/
abbrev witnessedHomologyProjection (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    PullbackModel.obj F p r n ⟶ (QuotientModel.complex F p 1).homology n :=
  PullbackModel.toKernel F p r n ≫ homologyProjection F p r n hr

/-- The actual witnessed maps commute with all offset transitions. -/
@[reassoc]
theorem witnessedHomologyProjection_transition (p : ℤ) (r s : ℕ) (n : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r ≤ s) :
    PullbackModel.map F p p r s le_rfl (by omega) n ≫
        witnessedHomologyProjection F p r n hr = witnessedHomologyProjection F p s n hs := by
  dsimp only [witnessedHomologyProjection]
  rw [← Category.assoc, PullbackModel.toKernel_map, Category.assoc,
    homologyProjection_transition F p r s n hr hs hrs]

/-- The witnessed finite homology projection agrees with its actual adjacent comparison. -/
@[reassoc]
theorem witnessedQuotientHomologyProjection_complexMap (p : ℤ) (r : ℕ) (n : ℤ)
    (hr : 1 ≤ r) [Mono (PullbackModel.laterInclusion F p r n)] :
    QuotientModel.witnessedHomologyProjection F p r n ≫ homologyMap (complexMap F p r hr) n =
      witnessedHomologyProjection F p r n hr := by
  dsimp only [QuotientModel.witnessedHomologyProjection, witnessedHomologyProjection,
    PullbackModel.kernelIso]
  rw [Category.assoc, quotientHomologyProjection_complexMap F p r n hr]

/-- Original cochain boundaries are near-cycles at every offset. -/
def boundaryLift (p : ℤ) (r : ℕ) (n : ℤ) :
    (F.obj (op p)).X (n - 1) ⟶ nearCycles F p r n :=
  CochainComplex.DecreasingDiagram.lift F p r n ((F.obj (op p)).d (n - 1) n) (by
    rw [nearCycleTest, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp])

/-- The boundary lift retains the original differential. -/
@[reassoc]
theorem boundaryLift_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    boundaryLift F p r n ≫ CochainComplex.DecreasingDiagram.ι F p r n =
      (F.obj (op p)).d (n - 1) n :=
  CochainComplex.DecreasingDiagram.lift_ι _ _ _ _ _ _

/-- The original boundary lift projects to the native adjacent first-boundary map. -/
@[reassoc]
theorem boundaryLift_cyclesMap (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    boundaryLift F p r n ≫ cyclesMap F p r n hr =
      (QuotientModel.projection F p 1).f (n - 1) ≫
        (QuotientModel.complex F p 1).toCycles (n - 1) n := by
  apply (cancel_mono ((QuotientModel.complex F p 1).iCycles n)).1
  simp only [Category.assoc, cyclesMap_i, boundaryLift_ι_assoc,
    HomologicalComplex.toCycles_i]
  exact ((QuotientModel.projection F p 1).comm (n - 1) n).symm

/-- The first-boundary inclusion into the cycle image is earned from original cochain lifts. -/
def firstBoundaryMap (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    kernel ((QuotientModel.complex F p 1).homologyπ n) ⟶ image (cyclesMap F p r n hr) := by
  let Q := QuotientModel.complex F p 1
  let h := cyclesMap F p r n hr
  let v := cokernel.π (image.ι h)
  have hv : Q.toCycles (n - 1) n ≫ v = 0 := by
    haveI : Epi ((QuotientModel.projection F p 1).f (n - 1)) := by infer_instance
    apply (cancel_epi ((QuotientModel.projection F p 1).f (n - 1))).1
    rw [comp_zero]
    calc
      (QuotientModel.projection F p 1).f (n - 1) ≫ (Q.toCycles (n - 1) n ≫ v) =
          (boundaryLift F p r n ≫ h) ≫ v := by
        rw [← Category.assoc, ← boundaryLift_cyclesMap F p r n hr]
      _ = (boundaryLift F p r n ≫ factorThruImage h) ≫ (image.ι h ≫ v) := by
        simpa only [Category.assoc] using
          congrArg (fun f => boundaryLift F p r n ≫ f ≫ v) (image.fac h).symm
      _ = 0 := by rw [cokernel.condition, comp_zero]
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega)
  let hc := Q.homologyIsCokernel (i := n - 1) (j := n) hprev
  let c := hc.desc (CokernelCofork.ofπ v hv)
  have hπ : Q.homologyπ n ≫ c = v :=
    hc.fac (CokernelCofork.ofπ v hv) WalkingParallelPair.one
  exact Abelian.monoLift (image.ι h) (kernel.ι (Q.homologyπ n)) (by
    change kernel.ι (Q.homologyπ n) ≫ v = 0
    rw [← hπ, ← Category.assoc, kernel.condition, zero_comp])

/-- The derived first-boundary map retains the native kernel inclusion. -/
@[reassoc]
theorem firstBoundaryMap_inclusion (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    firstBoundaryMap F p r n hr ≫ image.ι (cyclesMap F p r n hr) =
      kernel.ι ((QuotientModel.complex F p 1).homologyπ n) := by
  simp only [firstBoundaryMap, Abelian.monoLift_comp]

end CochainComplex.DecreasingDiagram.AdjacentProjection
