/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Penalized estimators for cutaneous gastric source reconstruction -/

@[expose] public section

namespace WantedExt.Biology.PenalizedGastricSourceReconstructionWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- Dipoles oriented along the organoaxial curve in a homogeneous volume conductor.
The indexed angle is between the dipole orientation and its direction to the electrode. -/
noncomputable def forwardMatrix {N D : ℕ} (σ : ℝ)
    (r θ : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  fun n i => Real.cos (θ n i) / (4 * Real.pi * σ * r n i ^ 2)

/-- Source activity obtained from the supplied basis and time-varying weights. -/
noncomputable def sourceActivity {D K T : ℕ}
    (H : Matrix (Fin K) (Fin D) ℝ) (W : Matrix (Fin K) (Fin T) ℝ) :
    Matrix (Fin D) (Fin T) ℝ :=
  fun i t => (H.transpose.mulVec (fun k => W k t)) i

/-- The initial difference is the initial weight, rather than zero. -/
noncomputable def temporalDifference {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ)
    (k : Fin K) (t : Fin T) : ℝ :=
  if t.val = 0 then W k t
  else W k t - W k ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

/-- Tikhonov regularization with the source's choice of identity regularizer. -/
noncomputable def tikhonovPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, W k t ^ 2

/-- The sum of the columnwise ℓ₁ norms, giving the LASSO objective. -/
noncomputable def lassoPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, |W k t|

/-- Gaussian random-walk regularization, including the initial squared norm. -/
noncomputable def randomWalkPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, temporalDifference W k t ^ 2

/-- Group sparsity of temporal differences, grouped by weight across all times. -/
noncomputable def groupDifferencePenalty {K T : ℕ}
    (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ k, Real.sqrt (∑ t, temporalDifference W k t ^ 2)

/-- Indices 0, 1, 2 and 3 select Tikhonov, LASSO, random walk and group differences. -/
noncomputable def penalty {K T : ℕ} (p : Fin 4) (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  match p.val with
  | 0 => tikhonovPenalty W
  | 1 => lassoPenalty W
  | 2 => randomWalkPenalty W
  | _ => groupDifferencePenalty W

/-- The squared Euclidean residual summed over the observation times, plus the penalty. -/
noncomputable def objective {N D K T : ℕ}
    (Y : Matrix (Fin N) (Fin T) ℝ) (A : Matrix (Fin N) (Fin D) ℝ)
    (H : Matrix (Fin K) (Fin D) ℝ) (lam : ℝ) (p : Fin 4)
    (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  (∑ t, ∑ n, (Y n t - (A.mulVec (fun i => sourceActivity H W i t)) n) ^ 2) +
    lam * penalty p W

/-- The four penalized estimator sets for gastric slow-wave reconstruction from cutaneous
multi-electrode recordings, with positive dimensions, conductivity and source-electrode
distances, a supplied basis matrix, and a nonnegative penalty coefficient. Each set contains
exactly the global minimizing weight matrices paired with their reconstructed source activity.

Additive white Gaussian noise is represented on the finite electrode-time grid by independent,
centered Gaussian samples of a common nonnegative variance. `HasLaw` includes almost-everywhere
measurability; the forward observation equation holds almost surely. Source weights are supplied
as a deterministic time series. Angles describe organoaxially oriented dipoles.

The penalties are Tikhonov with Γ = I, LASSO, Gaussian random walk (the objective solved by a
Kalman smoother in the source), and group sparsity of temporal differences. Both temporal
penalties include the initial weights. An estimate is any member of the corresponding set;
uniqueness and a posterior-density interpretation are not asserted. The supplied basis is
unrestricted; the separately printed Fourier indexing and Tikhonov closed form are not used.

Source: A. B. Allegra, A. A. Gharibans, G. E. Schamberg, D. C. Kunkel and T. P. Coleman,
"Bayesian inverse methods for spatiotemporal characterization of gastric electrical activity
from cutaneous multi-electrode recordings", PLOS ONE 14(10) (2019), e0220315, published version,
Methods (Forward model, Basis functions, MAP estimation for source localization and the four
penalty subsections), Eqs. (3)–(22), https://doi.org/10.1371/journal.pone.0220315. -/
public def_wanted penalizedEstimators
    (N D K T : ℕ) (hN : 0 < N) (hD : 0 < D) (hK : 0 < K) (hT : 0 < T)
    (σ : ℝ) (hσ : 0 < σ) (r θ : Matrix (Fin N) (Fin D) ℝ)
    (hr : ∀ n i, 0 < r n i) (H : Matrix (Fin K) (Fin D) ℝ)
    (W : Matrix (Fin K) (Fin T) ℝ) (X : Matrix (Fin D) (Fin T) ℝ)
    (hX : X = sourceActivity H W)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y ε : Ω → Matrix (Fin N) (Fin T) ℝ) (v : ℝ≥0)
    (hIndependent : iIndepFun (fun nt : Fin N × Fin T => fun ω => ε ω nt.1 nt.2) μ)
    (hGaussian : ∀ n t, HasLaw (fun ω => ε ω n t) (gaussianReal 0 v) μ)
    (hY : ∀ᵐ ω ∂μ, ∀ n t,
      Y ω n t = ((forwardMatrix σ r θ).mulVec (fun i => X i t)) n + ε ω n t)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    { estimates : Ω → Fin 4 →
        Set (Matrix (Fin K) (Fin T) ℝ × Matrix (Fin D) (Fin T) ℝ) //
      ∀ (ω : Ω) (p : Fin 4) (W_hat : Matrix (Fin K) (Fin T) ℝ)
          (X_hat : Matrix (Fin D) (Fin T) ℝ),
        (W_hat, X_hat) ∈ estimates ω p ↔
          IsMinOn (objective (Y ω) (forwardMatrix σ r θ) H lam p) Set.univ W_hat ∧
            X_hat = sourceActivity H W_hat }

end WantedExt.Biology.PenalizedGastricSourceReconstructionWanted
