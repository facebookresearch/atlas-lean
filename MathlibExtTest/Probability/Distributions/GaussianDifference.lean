/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianDifference

open MetaMathlibExt MeasureTheory ProbabilityTheory Matrix

/-! ### Differences of independent Gaussian vectors -/

-- The general statement in three dimensions.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → EuclideanSpace ℝ (Fin 3)} {a b : EuclideanSpace ℝ (Fin 3)}
    {S T : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hX : HasLaw X (multivariateGaussian a S) P) (hY : HasLaw Y (multivariateGaussian b T) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω => X ω - Y ω) (multivariateGaussian (a - b) (S + T)) P :=
  hXY.hasLaw_sub_multivariateGaussian hS hT hX hY

-- The hypotheses are satisfiable: the two coordinates of the product of two standard Gaussians
-- in the plane are independent standard Gaussians, and their difference is `N(0, 2 I)`.
example : HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.1 - ω.2)
    (multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have h := IndepFun.hasLaw_sub_multivariateGaussian (P := γ.prod γ)
    (X := Prod.fst) (Y := Prod.snd) (a := 0) (b := 0) PosSemidef.one PosSemidef.one
    ⟨by fun_prop, by rw [multivariateGaussian_zero_one]; exact measurePreserving_fst.map_eq⟩
    ⟨by fun_prop, by rw [multivariateGaussian_zero_one]; exact measurePreserving_snd.map_eq⟩
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  simpa only [sub_zero, two_smul] using h

/-! ### The isotropic Gaussian density -/

-- With `μ = 0` and `c = 1` the formula is the standard Gaussian density.
example (x : EuclideanSpace ℝ (Fin 3)) :
    multivariateGaussianPDFReal 0 ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x =
      stdGaussianPDFReal x := by
  rw [multivariateGaussianPDFReal_smul_one one_pos, stdGaussianPDFReal, sub_zero, mul_one, mul_one]

-- In the plane the density of `N(μ, c I)` is `(2π c)⁻¹ exp (-‖x - μ‖² / (2c))`.
example {c : ℝ} (hc : 0 < c) (μ x : EuclideanSpace ℝ (Fin 2)) :
    multivariateGaussianPDFReal μ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
      (2 * Real.pi * c)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * c)) := by
  rw [multivariateGaussianPDFReal_smul_one hc, Fintype.card_fin, Real.sq_sqrt (by positivity)]

-- Together with `multivariateGaussian_eq_withDensity`: the Lebesgue density of `N(μ, c I)`.
example {c : ℝ} (hc : 0 < c) (μ : EuclideanSpace ℝ (Fin 2)) :
    multivariateGaussian μ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      volume.withDensity fun x =>
        ENNReal.ofReal ((2 * Real.pi * c)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * c))) := by
  rw [multivariateGaussian_eq_withDensity μ (PosDef.one.smul hc)]
  congr 1
  funext x
  rw [multivariateGaussianPDFReal_smul_one hc, Fintype.card_fin, Real.sq_sqrt (by positivity)]

#print axioms ProbabilityTheory.IndepFun.hasLaw_sub_multivariateGaussian
#print axioms multivariateGaussianPDFReal_smul_one
