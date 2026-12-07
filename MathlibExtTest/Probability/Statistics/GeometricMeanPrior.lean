/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.GeometricMeanPrior

open MeasureTheory ProbabilityTheory WithLp
open ProbabilityTheory.FixedLogMean

-- No factors do not specify an arbitrary geometric mean: an empty product is one,
-- even with Lean's totalized division. This is why the restriction starts at dimension one.
example : ((∏ _ : Fin 0, (1 : ℝ)) ^ (1 / (0 : ℝ))) ≠ 2 := by norm_num

-- For a singleton, every scale gives the same point mass: no contrast survives centering.
example (a m : ℝ) : priorKernel 1 a m = Measure.dirac (toLp 2 fun _ : Fin 1 => m) := by
  have hz : (covBlock 1 a : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j
    simp [covBlock, Subsingleton.elim i j]
  simp [priorKernel_apply, hz, multivariateGaussian]

-- Away from the observed mean at scale zero this is the specified version, not uniqueness.
example : priorKernel 4 0 3 = Measure.dirac (toLp 2 fun _ : Fin 4 => (3 : ℝ)) := by
  rw [priorKernel_apply, zero_scale]

-- With two factors and scale two, both log variances are two and their covariance is minus two.
example : (covBlock 2 2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 2 ∧
    (covBlock 2 2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -2 := by norm_num [covBlock]

-- At q = 2 the omitted pair leaves an empty observation, so the conditional mean is just m.
example (m : ℝ) :
    let P := multivariateGaussian (toLp 2 fun _ : Fin 2 => m) (covBlock 2 2)
    let Y := fun x : EuclideanSpace ℝ (Fin 2) =>
      fun j : ↥((Finset.univ.erase (1 : Fin 2)).erase 0) => x j
    ∀ᵐ y ∂P.map Y, condDistrib (fun x => x 0) Y P y = gaussianReal m 2 := by
  have h := given_all_but_two (0 : Fin 2) 1 (by decide) m 2
  have empty : (Finset.univ.erase (1 : Fin 2)).erase 0 = ∅ := by decide
  have : IsEmpty (↥((Finset.univ.erase (1 : Fin 2)).erase 0)) := by rw [empty]; infer_instance
  filter_upwards [h] with y hy
  norm_num at hy ⊢
  simpa using hy

-- Non-first reference: coordinates 0 and 2 freely determine coordinate 1.
example (m : ℝ) (u : ↥(Finset.univ.erase (1 : Fin 3)) → ℝ) :
    (referenceChart 1 m u).val 1 = 3 * m - ∑ j, u j := by simp [referenceChart]

-- A proper marginal retains the denominator three, not its own size two.
example : (covBlock 3 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(1/3) ∧
    (covBlock 3 1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  constructor
  · norm_num [covBlock]
  · exact covariance_posDef (Fin.castLEEmb (by decide : 2 ≤ 3)) (by decide) one_ne_zero

-- In dimension three the paired update depends on the retained log coordinate.
example (m : ℝ) :
    let P := multivariateGaussian (toLp 2 fun _ : Fin 3 => m) (covBlock 3 2)
    let Y := fun x : EuclideanSpace ℝ (Fin 3) =>
      fun j : ↥((Finset.univ.erase (0 : Fin 3)).erase 2) => x j
    ∀ᵐ y ∂P.map Y, condDistrib (fun x => x 2) Y P y =
      gaussianReal ((3 * m - y ⟨1, by decide⟩) / 2) 2 := by
  have h := given_all_but_two (2 : Fin 3) 0 (by decide) m 2
  let : Unique ↥((Finset.univ.erase (0 : Fin 3)).erase 2) :=
    { default := ⟨1, by decide⟩
      uniq := by decide }
  filter_upwards [h] with y hy
  have hd : (default : ↥((Finset.univ.erase (0 : Fin 3)).erase 2)) = ⟨1, by decide⟩ := rfl
  norm_num [Fintype.sum_unique, hd] at hy ⊢
  exact hy

-- With q = 3, m = 4 and scale 2, a retained log value below 3 makes the conditional
-- center greater than 4.5, whereas half the retained value is below 1.5. This checks the
-- conditional law almost everywhere, without evaluating an arbitrary version at a null point.
example :
    let P := multivariateGaussian (toLp 2 fun _ : Fin 3 => (4 : ℝ)) (covBlock 3 2)
    let Y := fun x : EuclideanSpace ℝ (Fin 3) =>
      fun j : ↥((Finset.univ.erase (0 : Fin 3)).erase 2) => x j
    ∀ᵐ y ∂P.map Y, let t := y ⟨1, by decide⟩
      condDistrib (fun x => x 2) Y P y = gaussianReal ((12 - t) / 2) 2 ∧
      (t < 3 → 9 / 2 < (12 - t) / 2 ∧ t / 2 < 3 / 2) := by
  have h := given_all_but_two (2 : Fin 3) 0 (by decide) 4 2
  let : Unique ↥((Finset.univ.erase (0 : Fin 3)).erase 2) :=
    { default := ⟨1, by decide⟩, uniq := by decide }
  have hd : (default : ↥((Finset.univ.erase (0 : Fin 3)).erase 2)) = ⟨1, by decide⟩ := rfl
  filter_upwards [h] with y hy
  dsimp only
  norm_num [Fintype.sum_unique, hd] at hy
  exact ⟨hy, fun ht => ⟨by linarith, by linarith⟩⟩

-- At the retained input 2, the displayed Gaussian version is N(5,2), not N(1,2).
-- This compares formula values, not arbitrary conditional kernels at that single input.
example : gaussianReal (((3 : ℝ) * 4 - 2) / 2) 2 = gaussianReal 5 2 ∧
    gaussianReal (((3 : ℝ) * 4 - 2) / 2) 2 ≠ gaussianReal ((2 : ℝ) / 2) 2 := by
  norm_num
  intro h
  have e := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) h
  norm_num at e

-- Nonzero scale loses exactly one dimension, irrespective of its size.
example : (covBlock 7 3 : Matrix (Fin 7) (Fin 7) ℝ).rank = 6 :=
  covariance_rank (by decide) (by norm_num)
