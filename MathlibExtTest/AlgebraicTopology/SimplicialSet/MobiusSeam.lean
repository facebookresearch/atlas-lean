/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Realization
import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Sequence

open MobiusSeam CategoryTheory Limits HomologicalComplex
open scoped Simplicial unitInterval

noncomputable section

-- Both sides of the Mayer–Vietoris map are induced by the same oriented seam.
example : let z := (seamIso ℤ).symm (1 : ℤ)
    (bandIso ℤ false ((signed ℤ z).1), bandIso ℤ true ((signed ℤ z).2)) = (2, -2) := by
  intro z; rw [signed_read]; simp [z]

-- The seam, the left core, and the right core have different integral readings.
example : integralCoordinates (edgeClass ℤ both (Finsupp.single none 1)) = (2,0) := by
  rw [integral_read]; simp

example : integralCoordinates (edgeClass ℤ both (Finsupp.single (some R) 1)) = (1,1) := by
  rw [integral_read]; simp [L,R]

-- The first core minus the second survives but twice it bounds.
example : let w : entries ℤ both 1 := Finsupp.single (some L) 1 - Finsupp.single (some R) 1
    edgeClass ℤ both w ≠ 0 ∧ 2 • edgeClass ℤ both w = 0 := by
  intro w
  have e : integralCoordinates (edgeClass ℤ both w) = (0,1) := by
    rw [integral_read]; simp [w,L,R]
  constructor
  · intro h; rw [h,map_zero] at e; exact (show (0 : ZMod 2) ≠ 1 by decide) (congrArg Prod.snd e)
  · apply integralCoordinates.injective; rw [map_nsmul,e,map_zero]; decide +kernel

-- Every relation from a triangle kills the actual homology class.
example (A : Type) [AddCommGroup A] (T : Set Bool) (b : T) (v : A) :
    edgeClass A T (Finsupp.single (some b) (v+v) - Finsupp.single none v) = 0 :=
  (edgeClass_zero ..).mpr ⟨Finsupp.single b v,rel_single A T b v⟩

example (v : ℤ) : (chains ℤ both).d 2 1 (gen ℤ both 2 L v) =
    gen ℤ both 1 (some L) v + gen ℤ both 1 (some L) v - gen ℤ both 1 none v := triangle_d ..

-- With coefficients mod four there is a nonzero top cycle: do not infer H₂=0 for all groups.
example : ∃ z : H (ZMod 4) both 2, (secondDouble (ZMod 4) z).val = 2 ∧ z ≠ 0 := by
  let t : (doubleMap (ZMod 4)).ker := ⟨2, by change (2 : ZMod 4) + 2 = 0; decide⟩
  refine ⟨(secondDouble _).symm t, ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
  · intro h; have e := congrArg (fun z => (secondDouble (ZMod 4) z).val) h
    rw [LinearEquiv.apply_symm_apply,map_zero] at e
    exact (show (2 : ZMod 4) ≠ 0 by decide) e

example (x : H ℤ (oneBand false) 1 × H ℤ (oneBand true) 1) (h : glue ℤ x = 0) :
    ∃ z : H ℤ noBand 1, signed ℤ z = x := ((core_exact ℤ).1 x).mp h

-- Homology vanishes above the triangles, even for the unnormalized chain complex.
example : IsZero ((K both).homology (coeff ℤ) 5) := integral_groups.2 3

example (t : I) (b : Bool) : Geometry.phase ((realizedBand b).hom
    (SSet.toTop.map (SSet.stdSimplex.δ 1 ≫ chart b) (intervalChart.inv t))) =
    AddCircle.zsmulLoop 1 0 2 t := realized_seam b t

example (x : Geometry.Circle) : Geometry.phase (Geometry.core x) = x := Geometry.phase_core x

example (z : Geometry.Tri) : Geometry.phase (Geometry.stripHomeo (Geometry.triPoint z)) =
    ((z.val.1 + z.val.2 : ℝ) : Geometry.Circle) := Geometry.phase_read z

example (b : Bool) : front ≫ chart b = back ≫ chart b := chart_fold b

example : Function.Surjective (glue (ZMod 4)) := (core_exact _).2
