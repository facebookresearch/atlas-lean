/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Compatible finite corrections from a vanishing native cycle class

The boundary map onto the kernel of homology is epimorphic. Its pullback
provides one intrinsic cover and an actual finite primitive. A graded section
of a short exact quotient then gives a correction in the middle complex and a
compatible cycle in its left-hand complex, retaining the original class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex.FiniteBoundaryCorrection

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type w} {c : ComplexShape ι}
    (R : HomologicalComplex C c) {U : C}

/-- The native differential is corestricted to the actual homology kernel. -/
def boundaryToKernel (i j : ι) : R.X i ⟶ kernel (R.homologyπ j) :=
  kernel.lift (R.homologyπ j) (R.toCycles i j) (R.toCycles_comp_homologyπ i j)

/-- The corestriction is epi at the actual predecessor of the homology degree. -/
theorem boundaryToKernel_epi (i j : ι) (hi : c.prev j = i) :
    Epi (boundaryToKernel R i j) := by
  let S := ShortComplex.mk (R.toCycles i j) (R.homologyπ j)
    (R.toCycles_comp_homologyπ i j)
  have hS : S.Exact := S.exact_of_g_is_cokernel (R.homologyIsCokernel i j hi)
  exact hS.epi_kernelLift

/-- A vanishing native cycle class has an intrinsic boundary cover. -/
def cover (i j : ι) (z : U ⟶ R.cycles j) (hz : z ≫ R.homologyπ j = 0) : C :=
  pullback (boundaryToKernel R i j) (kernel.lift (R.homologyπ j) z hz)

def coverMap (i j : ι) (z : U ⟶ R.cycles j) (hz : z ≫ R.homologyπ j = 0) :
    cover R i j z hz ⟶ U :=
  pullback.snd (boundaryToKernel R i j) (kernel.lift (R.homologyπ j) z hz)

def primitive (i j : ι) (z : U ⟶ R.cycles j) (hz : z ≫ R.homologyπ j = 0) :
    cover R i j z hz ⟶ R.X i :=
  pullback.fst (boundaryToKernel R i j) (kernel.lift (R.homologyπ j) z hz)

theorem coverMap_epi (i j : ι) (hi : c.prev j = i)
    (z : U ⟶ R.cycles j) (hz : z ≫ R.homologyπ j = 0) : Epi (coverMap R i j z hz) := by
  haveI := boundaryToKernel_epi R i j hi
  change Epi (pullback.snd (boundaryToKernel R i j) (kernel.lift (R.homologyπ j) z hz))
  infer_instance

/-- The finite primitive and the original cycle agree on the same cover. -/
@[reassoc]
theorem primitive_projection (i j : ι)
    (z : U ⟶ R.cycles j) (hz : z ≫ R.homologyπ j = 0) :
    primitive R i j z hz ≫ R.d i j = coverMap R i j z hz ≫ z ≫ R.iCycles j := by
  have h : primitive R i j z hz ≫ boundaryToKernel R i j =
      coverMap R i j z hz ≫ kernel.lift (R.homologyπ j) z hz := pullback.condition
  simpa only [boundaryToKernel, Category.assoc, kernel.lift_ι_assoc,
    HomologicalComplex.toCycles_i] using
      congrArg (fun k => k ≫ kernel.ι (R.homologyπ j) ≫ R.iCycles j) h

end FiniteBoundaryCorrection

namespace CompatibleFiniteCorrection

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type w} {c : ComplexShape ι}
    (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact) {U : C}

include hS

/-- One finite primitive gives a compatible correction and left-hand cycle on one epi cover. -/
theorem exists_correction (i j : ι) (hi : c.prev j = i)
    (ρ : S.X₃.X i ⟶ S.X₂.X i) (hρ : ρ ≫ S.g.f i = 𝟙 _)
    (z : U ⟶ S.X₂.cycles j)
    (hz : (z ≫ cyclesMap S.g j) ≫ S.X₃.homologyπ j = 0) :
    ∃ (W : C) (q : W ⟶ U) (w : W ⟶ S.X₃.X i)
        (v : W ⟶ S.X₂.X i) (ζ : W ⟶ S.X₁.cycles j),
      Epi q ∧ v = w ≫ ρ ∧
        w ≫ S.X₃.d i j = q ≫ z ≫ cyclesMap S.g j ≫ S.X₃.iCycles j ∧
        ζ ≫ cyclesMap S.f j = q ≫ z - v ≫ S.X₂.toCycles i j ∧
        ζ ≫ S.X₁.homologyπ j ≫ homologyMap S.f j = q ≫ z ≫ S.X₂.homologyπ j := by
  haveI : Mono S.f := hS.mono_f
  let z₃ := z ≫ cyclesMap S.g j
  let W := FiniteBoundaryCorrection.cover S.X₃ i j z₃ hz
  let q := FiniteBoundaryCorrection.coverMap S.X₃ i j z₃ hz
  let w := FiniteBoundaryCorrection.primitive S.X₃ i j z₃ hz
  haveI : Epi q := FiniteBoundaryCorrection.coverMap_epi S.X₃ i j hi z₃ hz
  let v := w ≫ ρ
  have hv : v ≫ S.g.f i = w := by
    simp only [v, Category.assoc, hρ, Category.comp_id]
  have hw : w ≫ S.X₃.d i j = q ≫ z ≫ S.X₂.iCycles j ≫ S.g.f j := by
    simpa only [z₃, Category.assoc, HomologicalComplex.cyclesMap_i] using
      FiniteBoundaryCorrection.primitive_projection S.X₃ i j z₃ hz
  have hvg : v ≫ S.X₂.d i j ≫ S.g.f j = q ≫ z ≫ S.X₂.iCycles j ≫ S.g.f j := by
    calc
      _ = (v ≫ S.g.f i) ≫ S.X₃.d i j := by
        simpa only [Category.assoc] using congrArg (fun k => v ≫ k) (S.g.comm i j).symm
      _ = w ≫ S.X₃.d i j := congrArg (fun k => k ≫ S.X₃.d i j) hv
      _ = _ := hw
  let ε := q ≫ z - v ≫ S.X₂.toCycles i j
  have hε : ε ≫ cyclesMap S.g j = 0 := by
    apply (cancel_mono (S.X₃.iCycles j)).1
    simpa only [ε, Preadditive.sub_comp, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i_assoc, zero_comp] using sub_eq_zero.mpr hvg.symm
  let T := ShortComplex.mk (cyclesMap S.f j) (cyclesMap S.g j)
    (by rw [← cyclesMap_comp, S.zero, cyclesMap_zero])
  have hT : T.Exact := HomologicalComplex.cycles_left_exact S hS.exact j
  haveI : Mono T.f := by dsimp [T]; infer_instance
  let ζ := hT.lift ε hε
  have hζ : ζ ≫ cyclesMap S.f j = ε := hT.lift_f ε hε
  refine ⟨W, q, w, v, ζ, inferInstance, rfl, ?_, hζ, ?_⟩
  · simpa only [z₃, Category.assoc] using
      FiniteBoundaryCorrection.primitive_projection S.X₃ i j z₃ hz
  ·
    calc
      _ = ζ ≫ cyclesMap S.f j ≫ S.X₂.homologyπ j :=
        congrArg (fun k => ζ ≫ k) (HomologicalComplex.homologyπ_naturality S.f j)
      _ = ε ≫ S.X₂.homologyπ j := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ S.X₂.homologyπ j) hζ
      _ = _ := by
        simp only [ε, Preadditive.sub_comp, Category.assoc,
          HomologicalComplex.toCycles_comp_homologyπ, comp_zero, sub_zero]

end CompatibleFiniteCorrection

end HomologicalComplex
