/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.MolecularEvolution.ToroidalLangevin
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Wrapped Gaussian density, periodic drift, and the WOU mixture

`wrappedOUTransition` is the formula for the two-time conditional density of a
wrapped *Euclidean* OU process with the stationary initial winding law. Its
identification with that conditional law remains a wanted theorem. It is not a
Markov semigroup for the wrapped-normal Langevin diffusion, in general.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2,
Eqs. (7), (8), (12) and Corollary 1.
-/

@[expose] public section

open Matrix MeasureTheory

namespace Domains.Biology.MolecularEvolution.ToroidalDiffusions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centered Gaussian density for a symmetric positive definite covariance.
The expression is total, but singular matrices are not Gaussian densities of this form.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1 before Eq. (8). -/
noncomputable def gaussianDensity (C : Matrix ι ι ℝ) (z : Point ι) : ℝ :=
  Real.exp (-dotProduct z (C⁻¹ *ᵥ z) / 2) / Real.sqrt (anglePeriod ^ Fintype.card ι * C.det)

/-- The wrapped normal density adds the mass in all translated angular cells.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1 before Eq. (8). -/
noncomputable def wrappedDensity (C : Matrix ι ι ℝ) (μ x : Point ι) : ℝ :=
  ∑' k : ι → ℤ, gaussianDensity C (x - μ + turn k)

/-- The conditional winding weight given an observed principal angle.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8). -/
noncomputable def windingWeight (C : Matrix ι ι ℝ) (μ x : Point ι) (k : ι → ℤ) : ℝ :=
  gaussianDensity C (x - μ + turn k) / wrappedDensity C μ x

/-- The wrapped density is periodic in the observed angle.

Derived here by translating the lattice index in the series.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1 before Eq. (8). -/
theorem wrappedDensity_periodic (C : Matrix ι ι ℝ) (μ : Point ι) :
    IsPeriodic (wrappedDensity C μ) := by
  intro x r
  unfold wrappedDensity
  calc
    _ = ∑' k : ι → ℤ, gaussianDensity C (x - μ + turn (k + r)) := by
      apply tsum_congr
      intro k
      rw [turn_add]
      congr 1
      abel
    _ = _ := (Equiv.addRight r).tsum_eq (fun k => gaussianDensity C (x - μ + turn k))

/-- When the observed angle is shifted by a whole turn vector, its winding labels
are translated by that vector.

Derived here from periodicity of the density denominator.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8). -/
theorem windingWeight_shift (C : Matrix ι ι ℝ) (μ x : Point ι) (k r : ι → ℤ) :
    windingWeight C μ (x + turn r) k = windingWeight C μ x (k + r) := by
  unfold windingWeight
  rw [wrappedDensity_periodic C μ x r, turn_add]
  congr 2
  abel

/-- For a positive determinant and a summable Gaussian cell series, the wrapped
density and every winding weight are strictly positive, and the weights sum to one.

Derived here from pointwise positivity and division by the positive cell sum.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eqs. (8), (12). -/
theorem windingWeight_normalized (C : Matrix ι ι ℝ) (μ x : Point ι) (hC : 0 < C.det)
    (hs : Summable fun k : ι → ℤ => gaussianDensity C (x - μ + turn k)) :
    0 < wrappedDensity C μ x ∧ (∀ k, 0 < windingWeight C μ x k) ∧
    (∑' k : ι → ℤ, windingWeight C μ x k) = 1 := by
  have hp (k : ι → ℤ) : 0 < gaussianDensity C (x - μ + turn k) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos (pow_pos anglePeriod_pos _) hC))
  have hd : 0 < wrappedDensity C μ x := (hp 0).trans_le (hs.le_tsum 0 fun k _ => (hp k).le)
  refine ⟨hd, fun k => div_pos (hp k) hd, ?_⟩
  unfold windingWeight
  rw [tsum_div_const]
  exact div_self hd.ne'

/-- The mean winding displacement under the conditional winding law.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8). -/
noncomputable def meanTurn (C : Matrix ι ι ℝ) (μ x : Point ι) : Point ι :=
  fun i => ∑' k : ι → ℤ, windingWeight C μ x k * turn k i

/-- The winding mean subtracts the displacement added to the observed position.

Derived here by reindexing the series and using that winding weights sum to one.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8) and Fig. 5. -/
theorem meanTurn_shift (C : Matrix ι ι ℝ) (μ x : Point ι) (r : ι → ℤ)
    (hs : Summable (windingWeight C μ x))
    (h1 : (∑' k : ι → ℤ, windingWeight C μ x k) = 1)
    (hm : ∀ i, Summable fun k : ι → ℤ => windingWeight C μ x k * turn k i) :
    meanTurn C μ (x + turn r) = meanTurn C μ x - turn r := by
  funext i
  change (∑' k, windingWeight C μ (x + turn r) k * turn k i) = _
  calc
    _ = ∑' k : ι → ℤ, windingWeight C μ x (k + r) * (turn (k + r) i - turn r i) := by
      apply tsum_congr
      intro k
      rw [windingWeight_shift, turn_add]
      simp
    _ = ∑' k : ι → ℤ, windingWeight C μ x k * (turn k i - turn r i) :=
      (Equiv.addRight r).tsum_eq (fun k => windingWeight C μ x k * (turn k i - turn r i))
    _ = _ := by
      simp only [mul_sub, (hm i).tsum_sub (hs.mul_right _), tsum_mul_right, h1, one_mul,
        meanTurn, Pi.sub_apply]

/-- Parameters of the reversible Euclidean OU process: the noise covariance is
nondegenerate and one half of `A⁻¹ Σ` is a positive definite covariance.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1, Eq. (7). -/
structure OUParameters (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mean : Point ι
  rate : Matrix ι ι ℝ
  noise : Matrix ι ι ℝ
  rate_unit : IsUnit rate.det
  noise_posDef : noise.PosDef
  cov_posDef : ((1 / 2 : ℝ) • (rate⁻¹ * noise)).PosDef

/-- The stationary covariance of the reversible OU process.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1, Eq. (7). -/
noncomputable def stationaryCov (p : OUParameters ι) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (p.rate⁻¹ * p.noise)

/-- The rate times the stationary covariance is half the noise covariance.

Derived here using the inverse of the nonsingular rate matrix.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1, Eq. (7). -/
theorem rate_mul_stationaryCov (p : OUParameters ι) :
    p.rate * stationaryCov p = (1 / 2 : ℝ) • p.noise := by
  rw [stationaryCov, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ p.rate_unit, one_mul]

/-- Half the noise matrix times the stationary precision yields the OU rate.

Derived here from `A C = Σ/2` by right multiplication by the stationary precision.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eqs. (7)–(8). -/
theorem half_noise_mul_precision (p : OUParameters ι) :
    (1 / 2 : ℝ) • (p.noise * (stationaryCov p)⁻¹) = p.rate := by
  have hp : (stationaryCov p).PosDef := p.cov_posDef
  have hu : IsUnit (stationaryCov p).det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [← Matrix.smul_mul, ← rate_mul_stationaryCov]
  exact Matrix.mul_nonsing_inv_cancel_right (stationaryCov p) p.rate hu

/-- The Euclidean OU drift is linear toward `mean`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (7). -/
noncomputable def euclideanOUDrift (p : OUParameters ι) (x : Point ι) : Point ι :=
  p.rate *ᵥ (p.mean - x)

/-- The linear Euclidean OU drift is not periodic in any positive dimension.
This is why wrapping the Euclidean equation is not the periodic lift of Eq. (8).

Derived here: nonsingularity of the rate makes a nonzero winding displacement
produce a nonzero change in the linear drift.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Definition 1,
Eq. (7), and Fig. 4. -/
theorem euclideanOUDrift_not_periodic [Nonempty ι] (p : OUParameters ι) :
    ¬ IsPeriodic (euclideanOUDrift p) := by
  intro H
  have hinj : Function.Injective p.rate.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr p.rate_unit)
  have h := hinj (H p.mean (fun _ => 1))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := congrFun h i
  simp [turn] at hi
  linarith [anglePeriod_pos]

/-- The wrapped-normal Langevin drift of Eq. (8), with the winding mean
subtracted from the displacement toward the equilibrium angle.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8). -/
noncomputable def wrappedNormalDrift (p : OUParameters ι) (x : Point ι) : Point ι :=
  p.rate *ᵥ (p.mean - x - meanTurn (stationaryCov p) p.mean x)

/-- Given the differentiated wrapped-density score, the constant-covariance
Langevin drift reduces algebraically to Eq. (8). Differentiating the infinite
density series is a separate analytic step.

Derived here using the identity between half the noise times the precision and `A`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eqs. (6)–(8). -/
theorem wrappedNormalDrift_of_score (p : OUParameters ι) (x : Point ι)
    (hs : (fun j => axisDeriv j (Real.log ∘ wrappedDensity (stationaryCov p) p.mean) x) =
      (stationaryCov p)⁻¹ *ᵥ (p.mean - x - meanTurn (stationaryCov p) p.mean x)) :
    langevinDrift (wrappedDensity (stationaryCov p) p.mean) (fun _ => p.noise) x =
      wrappedNormalDrift p x := by
  rw [langevin_constant, hs, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec,
    half_noise_mul_precision]
  rfl

/-- The Eq. (8) drift is periodic when the defining probability and first-moment
series have their usual values.

Derived here: the winding mean cancels the whole turn added to the angle.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8) and Fig. 5. -/
theorem wrappedNormalDrift_periodic (p : OUParameters ι)
    (hs : ∀ x, Summable (windingWeight (stationaryCov p) p.mean x))
    (h1 : ∀ x, (∑' k : ι → ℤ, windingWeight (stationaryCov p) p.mean x k) = 1)
    (hm : ∀ x i, Summable fun k : ι → ℤ => windingWeight (stationaryCov p) p.mean x k * turn k i) :
    IsPeriodic (wrappedNormalDrift p) := by
  intro x r
  unfold wrappedNormalDrift
  rw [meanTurn_shift _ _ _ _ (hs x) (h1 x) (hm x)]
  congr 1
  abel

/-- The OU mean attenuation matrix `exp(-t A)`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.2.2 before Eq. (12). -/
noncomputable def attenuation (p : OUParameters ι) (t : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (-(t • p.rate))

/-- The conditional mean of the Euclidean OU position from `x`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.2.2 before Eq. (12). -/
noncomputable def transitionMean (p : OUParameters ι) (t : ℝ) (x : Point ι) : Point ι :=
  p.mean + attenuation p t *ᵥ (x - p.mean)

/-- The conditional covariance of the Euclidean OU position, integrating
`exp(-sA) Σ exp(-sA)ᵀ` entrywise from zero to `t`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.2.2 before Eq. (12). -/
noncomputable def transitionCov (p : OUParameters ι) (t : ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ s in (0 : ℝ)..t, (attenuation p s * p.noise * (attenuation p s)ᵀ) i j

/-- At time zero the conditional mean is the initial point and the new covariance is zero.

Derived here by evaluating the exponential and the integral at time zero.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Corollary 1(i). -/
theorem transition_zero (p : OUParameters ι) (x : Point ι) :
    transitionMean p 0 x = x ∧ transitionCov p 0 = 0 := by
  constructor
  · simp [transitionMean, attenuation]
  · ext i j
    simp [transitionCov]

/-- The countable mixture in Eq. (12), defined as a density for positive times.
The starting winding is drawn from the stationary conditional winding law.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (12). -/
noncomputable def wrappedOUTransition (p : OUParameters ι) (t : ℝ) (x y : Point ι) : ℝ :=
  ∑' m : ι → ℤ, windingWeight (stationaryCov p) p.mean x m *
    wrappedDensity (transitionCov p t) (transitionMean p t (x + turn m)) y

/-- The mixture is periodic in both the starting and ending angle.

Derived here by reindexing the starting winding and translating the ending series.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (12). -/
theorem wrappedOUTransition_periodic (p : OUParameters ι) (t : ℝ) (x y : Point ι) :
    IsPeriodic (fun x' => wrappedOUTransition p t x' y) ∧
      IsPeriodic (fun y' => wrappedOUTransition p t x y') := by
  constructor
  · intro x' r
    unfold wrappedOUTransition
    calc
      _ = ∑' m : ι → ℤ, windingWeight (stationaryCov p) p.mean x' (m + r) *
          wrappedDensity (transitionCov p t) (transitionMean p t (x' + turn (m + r))) y := by
        apply tsum_congr
        intro m
        have h : x' + turn r + turn m = x' + turn (m + r) := by
          rw [turn_add]
          abel
        rw [windingWeight_shift, h]
      _ = _ := (Equiv.addRight r).tsum_eq (fun m => windingWeight (stationaryCov p) p.mean x' m *
        wrappedDensity (transitionCov p t) (transitionMean p t (x' + turn m)) y)
  · intro y' r
    unfold wrappedOUTransition
    apply tsum_congr
    intro m
    rw [wrappedDensity_periodic]

end Domains.Biology.MolecularEvolution.ToroidalDiffusions
