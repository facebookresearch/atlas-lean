/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.TruncatedGaussianCopulaFit
open ProbabilityTheory ProbabilityTheory.TruncatedGaussianCopula MeasureTheory

noncomputable section

-- Values below and exactly at the cutoff collapse to the same point; a survivor is unshifted.
example : observe 2 (-4) = 0 ∧ observe 2 2 = 0 ∧ observe 2 3 = 3 := by norm_num [observe]

-- A tie in just one coordinate scores zero even when the other one is strictly ordered.
example : tauKernel ![(observe 2 1, (7 : ℝ)), (observe 2 2, 1)] = 0 := by
  norm_num [tauKernel, observe, Real.sign]

-- A zero versus a survivor is not a tie. These orders disagree, so the contribution is -1.
example : tauKernel ![(observe 2 2, (7 : ℝ)), (observe 2 3, 1)] = -1 := by
  norm_num [tauKernel, observe, Real.sign]

-- Strictly ordered survivors in both coordinates contribute +1.
example : tauKernel ![(observe 1 4, observe 2 8), (observe 1 3, observe 2 7)] = 1 := by
  norm_num [tauKernel, observe, Real.sign]

-- A nonidentity transform distinguishes the raw cutoff 1 from the normal cutoff -2.
example {P : Measure (Fin 2 → ℝ)} {S} (h : IsCopulaLaw P (fun _ u => u - 3) S) :
    P.real {u | observe 1 (u 0) = 0} = cdf (gaussianReal 0 1) (-2) := by
  convert h.prob_zero 0 (by norm_num : (0 : ℝ) < 1) using 1; norm_num

example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    P {u | observe 1 (u 0) = 3} = 0 := h.measure_singleton_of_ne_zero 0 1 (by norm_num)

-- Coordinates 0 and 1 in A are independent; in B their covariance is r.
-- The last pair of signs also differs, at the same nonzero r.
example : sigmaA (1/2) 0 1 = 0 ∧ sigmaB (1/2) 0 1 = 1/2 ∧
    sigmaA (1/2) 2 3 = -(1/2) ∧ sigmaB (1/2) 2 3 = 1/2 := by
  norm_num [sigmaA, sigmaB]

example (a : ℝ) : bridge a (-2) 0 = 0 := bridge_zero _ _

-- Endpoint zero fractions do not silently become the finite threshold zero.
example : thresholdEstimate ![(0 : ℝ), 0] = none ∧ thresholdEstimate ![(1 : ℝ), 2] = none := by
  norm_num [thresholdEstimate, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

example : thresholdEstimate ![(0 : ℝ), 2] = some (cdfQuantile (gaussianReal 0 1) (1/2)) := by
  norm_num [thresholdEstimate, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

-- A support gap: even at a positive value below the cutoff, the CDF is just the zero mass.
example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    P.real {u | observe 2 (u 0) ≤ 1} = cdf (gaussianReal 0 1) (f 0 2) := by
  rw [h.observed_cdf 0 (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- A nonempty model: the identity transform and identity covariance give an actual copula law.
example : IsCopulaLaw (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (fun _ u => u) 1 where
  strictMono _ := strictMono_id
  posSemidef := Matrix.PosSemidef.one
  diag_one _ := by simp
  gaussian := by
    constructor
    · change AEMeasurable (WithLp.toLp 2) _
      fun_prop
    · simpa using (map_pi_eq_stdGaussian (ι := Fin 2))

-- A column with no zeros has no finite threshold, hence cannot supply a finite pair fit.
example (r : ℝ) : ¬ IsPairFit ![(1 : ℝ), 2] ![0, 1] r := by
  rintro ⟨_, _, a, b, ha, _⟩
  norm_num [thresholdEstimate, Finset.univ_fin2,
    Finset.filter_insert, Finset.filter_singleton] at ha

-- The one-coordinate elementwise fit has no off-diagonal equations.
example : IsElementwiseFit (fun _ : Fin 2 => fun _ : Fin 1 => (0 : ℝ)) 1 := by
  refine ⟨Matrix.isSymm_one, fun _ => by simp, fun j k h => ?_⟩
  exact (h (Subsingleton.elim j k)).elim

-- With one coordinate, a neighborhood fit must set its sole coefficient to zero.
example : UsesSparseFit (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 := by
  refine ⟨by norm_num, Or.inl (fun j => ⟨rfl, fun v hv => ?_⟩)⟩
  have he : v = 0 := funext fun i => (congrArg v (Subsingleton.elim i j)).trans hv
  subst v
  exact le_rfl

-- Projecting the identity can leave it unchanged; the objective is nonnegative.
example : IsNearestCorrelation (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  refine ⟨Matrix.PosSemidef.one, fun _ => by simp, fun B _ _ => ?_⟩
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  positivity

example {C : Matrix (Fin 2) (Fin 2) ℝ} (h : C.PosSemidef) : (shrink (1/100) C).PosDef :=
  shrink_posDef h (by norm_num) (by norm_num)

-- Endpoints are legitimate singular covariance matrices, not a fallback to a Dirac law.
example : (sigmaA (-1)).PosSemidef ∧ (sigmaB 1).PosSemidef :=
  ⟨(bridge_matrices_posSemidef (r := -1) (by constructor <;> norm_num)).1,
   (bridge_matrices_posSemidef (r := 1) (by constructor <;> norm_num)).2⟩

example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    (2 : ℝ) ∈ (P.map (fun u => observe 2 (u 0))).support := by
  rw [h.support_observed 0 (by norm_num : (0 : ℝ) < 2)]
  exact Or.inr le_rfl

#print axioms IsCopulaLaw.mean_zeroFraction
#print axioms IsCopulaLaw.support_observed
#print axioms IsCopulaLaw.marginal
#print axioms IsCopulaLaw.prob_zero_pos
#print axioms observe_mem
#print axioms observe_eq_zero_iff
#print axioms observe_lt_iff
#print axioms bridge_matrices_posSemidef
#print axioms IsCopulaLaw.observed_cdf
#print axioms shrink_posDef
#print axioms IsCopulaLaw.prob_zero
#print axioms IsCopulaLaw.measure_singleton_of_ne_zero
#print axioms sign_observe_sub
#print axioms mean_sampleTau
#print axioms bridge_zero
#print axioms unique_fit_on_image
