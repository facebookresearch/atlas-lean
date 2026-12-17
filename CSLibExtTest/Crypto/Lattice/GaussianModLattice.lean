/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Lattice.GaussianModLattice
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # A Gaussian reduced modulo a lattice is close to uniform -/

namespace CSLibExtTest.Crypto.Lattice.GaussianModLattice

open Cslib.Crypto.GaussianModLattice Cslib.Crypto.SmoothingParameter
open Cslib.Crypto.DiscreteGaussian MathlibExt.Probability.TotalVariationDistance MeasureTheory

/-- The standard basis of the Euclidean plane. -/
noncomputable abbrev planeBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The integer lattice `ℤ²` of the Euclidean plane, spanned by the standard basis. -/
noncomputable abbrev integerLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range planeBasis)

/-- The cell of the standard basis, the unit square `[0, 1)²`, has area `1`. -/
theorem volume_fundamentalDomain_planeBasis :
    volume (ZSpan.fundamentalDomain planeBasis) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped planeBasis volume),
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]

/-- On the torus `ℝ² / ℤ²`, the uniform law gives a measurable set `B` the area of the points of
the unit square whose class lies in `B`. -/
theorem uniformModLattice_integerLattice_apply
    (B : Set (EuclideanSpace ℝ (Fin 2) ⧸ integerLattice.toAddSubgroup)) (hB : MeasurableSet B) :
    (uniformModLattice integerLattice planeBasis).toMeasure B =
      volume (QuotientAddGroup.mk ⁻¹' B ∩ ZSpan.fundamentalDomain planeBasis) := by
  change (Measure.map _ (_ • _)) B = _
  rw [Measure.map_apply QuotientAddGroup.measurable_coe hB, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    volume_fundamentalDomain_planeBasis, inv_one, one_mul,
    Measure.restrict_apply (QuotientAddGroup.measurable_coe hB)]

/-- The uniform law on `ℝ² / ℤ²` is a probability law. -/
example : (uniformModLattice integerLattice planeBasis).toMeasure Set.univ = 1 := by
  rw [uniformModLattice_integerLattice_apply _ MeasurableSet.univ, Set.preimage_univ,
    Set.univ_inter, volume_fundamentalDomain_planeBasis]

/-- For `s > 0`, the Gaussian of width `s` and center `c`, reduced modulo `ℤ²`, is a probability
law: its total mass before normalization is finite and positive. -/
example (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin 2)) :
    (gaussianModLattice integerLattice s c).toMeasure Set.univ = 1 := by
  have ha : 0 < Real.pi / s ^ 2 := by positivity
  have hi : Integrable fun x : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (-(Real.pi / s ^ 2) * ‖x‖ ^ 2) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 2)) (b := Complex.ofReal (Real.pi / s ^ 2))
      (by rw [Complex.ofReal_re]; exact ha) 0 0).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] using h
  have hint : Integrable fun x => gaussianFunction s c x := by
    refine (hi.comp_sub_right c).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [gaussianFunction]
    ring_nf
  change (Measure.map _ (_ • _)) Set.univ = 1
  rw [Measure.map_apply QuotientAddGroup.measurable_coe MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  refine ENNReal.inv_mul_cancel ?_ hint.lintegral_lt_top.ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_pos.mpr (integral_exp_pos hint)).ne'

/-- On `ℝ² / ℤ²`, the total variation distance between the Gaussian of width `s > 0` and the
uniform law is at most half the Gaussian mass `ρ_{1/s}` of the nonzero dual vectors. -/
example (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (totalVariationDist (gaussianModLattice integerLattice s c).toMeasure
        (uniformModLattice integerLattice planeBasis).toMeasure) ≤
      gaussianMass (E := EuclideanSpace ℝ (Fin 2)) (1 / s) 0
        (↑(dualLattice integerLattice) \ {0}) / 2 :=
  (gaussianModLattice_closeToUniform integerLattice planeBasis rfl s hs c).1

/-- On `ℝ² / ℤ²`, for `ε > 0` and a width `s` at least the smoothing parameter `η_ε(ℤ²)`, the
total variation distance between the Gaussian and the uniform law is at most `ε / 2`. -/
example (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (hε : 0 < ε)
    (hle : smoothingParameter integerLattice ε ≤ s) :
    totalVariationDist (gaussianModLattice integerLattice s c).toMeasure
      (uniformModLattice integerLattice planeBasis).toMeasure ≤ ε / 2 :=
  (gaussianModLattice_closeToUniform integerLattice planeBasis rfl s hs c).2 ε hε hle

end CSLibExtTest.Crypto.Lattice.GaussianModLattice
