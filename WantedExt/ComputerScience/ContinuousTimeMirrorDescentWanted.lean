/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Analysis.Convex.MirrorDescent

/-- The second Fréchet derivative, identified with an operator by the Euclidean inner product. -/
noncomputable def hessian {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ Φ) x)

/-- The outward normal cone, with `⟪n, y - x⟫ ≤ 0` for every `y ∈ K`. -/
def normalCone {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {n | x ∈ K ∧ ∀ y ∈ K, inner ℝ n (y - x) ≤ 0}

/-- A trajectory on nonnegative time; absolute continuity is required on every finite horizon.
The normal vector is `-(∇²Φ(x) ẋ + c)`, so the inclusion has the outward-normal sign. -/
def IsContinuousTimeMirrorDescent {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (c x : ℝ → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  x 0 = x₀ ∧
    (∀ t ≥ 0, x t ∈ K) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ∃ v : EuclideanSpace ℝ (Fin N), HasDerivAt x v t ∧
        -(hessian Φ (x t) v + c t) ∈ normalCone K (x t)

/-- **Existence and conditional uniqueness of continuous-time mirror descent.** A continuous
cost on nonnegative time and a twice differentiable, strongly convex regularizer on a compact
convex set, with continuous inverse Hessian, admit an absolutely continuous trajectory from
each initial point, satisfying `∇²Φ(x(t)) ẋ(t) ∈ -c(t) - N_K(x(t))` almost everywhere.
If the Hessian is Lipschitz on the set and the cost is locally Lipschitz on nonnegative time,
the trajectory is unique there.

The regularizer is represented by an ambient extension: both Fréchet derivatives exist at
every point of `K`, including its boundary. Strong convexity is expressed by the equivalent
Bregman lower bound with positive modulus `α`. The inverse is explicitly two-sided; no
totalized inverse is used. Absolute continuity means absolute continuity on every bounded
time interval. Membership of `x₀` supplies nonemptiness, and uniqueness compares only
nonnegative times.

Sources: S. Bubeck, M. B. Cohen, Y. T. Lee, J. R. Lee and A. Mądry,
*k-Server via Multiscale Entropic Regularization*, STOC (2018), arXiv:1711.01085;
S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee,
*Metrical Task Systems on Trees via Mirror Descent and Unfair Gluing*, SODA (2019),
SIAM Journal on Computing 50(3) (2021), arXiv:1807.04404. -/
theorem_wanted continuous_time_mirror_descent_exists_unique
    (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (α : ℝ) (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K,
      α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hHinv : ContinuousOn Hinv K)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      IsContinuousTimeMirrorDescent K Φ c x x₀ ∧
        ((∃ L : ℝ≥0, LipschitzOnWith L (hessian Φ) K) →
          LocallyLipschitzOn (Set.Ici 0) c →
          ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
            IsContinuousTimeMirrorDescent K Φ c y x₀ → Set.EqOn y x (Set.Ici 0))

end MathlibExt.Analysis.Convex.MirrorDescent
