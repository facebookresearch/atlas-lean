/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.FisherKPPExistence
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace WantedExt.Biology.SpatialSIRSpreadingWanted

open Filter Real MeasureTheory
open scoped Topology

/-- The spatial domain, with its Euclidean norm and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A nonnegative classical solution `(S, I)` on the plane of the spatial SIR system with
immobile susceptibles, `∂ₜS = -β S I` and `∂ₜI = d ΔI - α I + β S I` for `t > 0`, with
`I(t, ·)` twice continuously differentiable, `S` and `I` continuous on `[0, ∞) × ℝ²` and
bounded on `[0, T] × ℝ²` for each `T > 0`. -/
def IsSpatialSolution (d α β : ℝ) (S I : ℝ → Plane → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Plane => S p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × Plane => I p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ X : Plane,
    0 ≤ S t X ∧ S t X ≤ C ∧ 0 ≤ I t X ∧ I t X ≤ C) ∧
  ∀ t : ℝ, 0 < t → ∀ X : Plane,
    ContDiffAt ℝ 2 (I t) X ∧
    HasDerivAt (fun s => S s X) (-(β * S t X * I t X)) t ∧
    HasDerivAt (fun s => I s X)
      (d * Laplacian.laplacian (I t) X - α * I t X + β * S t X * I t X) t

/-- The cumulative infection `v(t, X) = ∫₀ᵗ I(s, X) ds` at each point `X`. -/
noncomputable def cumulativeInfection (I : ℝ → Plane → ℝ) (t : ℝ) (X : Plane) : ℝ :=
  ∫ s in (0 : ℝ)..t, I s X

/-- A positive bounded stationary solution of `-d Δw = f(w) + I₀`.
The spatial equation is distributional, tested against smooth compactly supported functions,
so continuous initial data do not require an additional Hölder assumption. -/
def IsStationary (d : ℝ) (f : ℝ → ℝ) (I₀ w : Plane → ℝ) : Prop :=
  Continuous w ∧ (∀ X, 0 < w X) ∧ Bornology.IsBounded (Set.range w) ∧
  ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
    -d * (∫ X : Plane, w X * Laplacian.laplacian (φ : Plane → ℝ) X) =
      ∫ X : Plane, (f (w X) + I₀ X) * φ X

/-- Uniform convergence to the stationary profile inside the expanding disk, and to zero
outside the faster expanding disk, for every `0 < ε < c`. -/
def SpreadsAtSpeed (v : ℝ → Plane → ℝ) (w : Plane → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < c → ∀ δ : ℝ, 0 < δ →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      (∀ X : Plane, ‖X‖ ≤ (c - ε) * t → |v t X - w X| < δ) ∧
      (∀ X : Plane, (c + ε) * t ≤ ‖X‖ → |v t X| < δ)

/-- **Spreading speed of the spatial SIR model with immobile susceptibles.**
For positive `d, α, β, S₀`, continuous, nonnegative, nonzero, compactly supported `I₀`,
and a nonnegative classical solution bounded on finite time strips with initial data
`S(0,X) = S₀` and `I(0,X) = I₀(X)`, assume `R₀ = S₀ β / α > 1`.
The cumulative infection reduces the system to a source-driven Fisher–KPP equation with
`f(v) = S₀ (1 - exp(-β v)) - α v`. Its speed is
`c = 2 sqrt(d α (R₀ - 1)) = 2 sqrt(d f'(0))`.
There is a unique positive bounded stationary profile, tending at spatial infinity to the
unique positive zero `v*` of `f`. The cumulative infection converges uniformly to this profile
inside speed `c - ε` and to zero outside speed `c + ε`. Final susceptibles are
`S₀ exp(-β w(X))`; hence the final fraction infected tends to `1 - exp(-β v*)` at infinity.

Continuity of the initial infection and the bounded classical solution class make explicit
the Cauchy-problem interpretation in the source. Spatial equations for the cumulative
infection and stationary profile are stated distributionally, which agrees with the classical
equations whenever these functions are twice continuously differentiable. Uniform error
bounds express the two maximum limits without presupposing an exterior maximum.

Related prerequisites are the one-dimensional logistic front theorem
`MathlibExt.Biology.Dynamics.FisherKPP.exists_isFront_of_le` and homogeneous SIR final-size
relation `MathlibExt.Biology.Epidemiology.SIR.IsSolution.final_size`.

Source: H. Berestycki, J.-M. Roquejoffre and L. Rossi,
"Propagation of Epidemics Along Lines with Fast Diffusion",
Bulletin of Mathematical Biology 83 (2021), 2, Section 3.1,
Equations 3–6 and Theorem 3.3, https://doi.org/10.1007/s11538-020-00826-8. -/
public theorem_wanted spreading_speed (d α β S₀ : ℝ) (I₀ : Plane → ℝ)
    (S I : ℝ → Plane → ℝ) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hS₀ : 0 < S₀)
    (hI₀_cont : Continuous I₀) (hI₀_nonneg : ∀ X, 0 ≤ I₀ X)
    (hI₀_compact : HasCompactSupport I₀) (hI₀_nonzero : I₀ ≠ 0)
    (hsol : IsSpatialSolution d α β S I)
    (hS_initial : ∀ X, S 0 X = S₀) (hI_initial : ∀ X, I 0 X = I₀ X)
    (hR₀ : 1 < S₀ * β / α) :
    let R₀ := S₀ * β / α
    let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
    let c := 2 * sqrt (d * α * (R₀ - 1))
    let v := cumulativeInfection I
    ConcaveOn ℝ Set.univ f ∧ f 0 = 0 ∧ deriv f 0 = α * (R₀ - 1) ∧
    0 < c ∧ c = 2 * sqrt (d * deriv f 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ X : Plane, S t X = S₀ * exp (-β * v t X)) ∧
    (∀ X : Plane, v 0 X = 0) ∧
    (∀ t : ℝ, 0 < t →
      (∀ X : Plane, HasDerivAt (fun s => v s X) (I t X) t) ∧
      ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
        (∫ X : Plane, I t X * φ X) -
            d * (∫ X : Plane, v t X * Laplacian.laplacian (φ : Plane → ℝ) X) =
          ∫ X : Plane, (f (v t X) + I₀ X) * φ X) ∧
    ∃ (vStar : ℝ) (w : Plane → ℝ),
      0 < vStar ∧ f vStar = 0 ∧ (∀ z : ℝ, 0 < z → f z = 0 → z = vStar) ∧
      IsStationary d f I₀ w ∧
      (∀ u : Plane → ℝ, IsStationary d f I₀ u → u = w) ∧
      Tendsto w (cocompact Plane) (𝓝 vStar) ∧
      SpreadsAtSpeed v w c ∧
      (∀ X : Plane, Tendsto (fun t => S t X) atTop (𝓝 (S₀ * exp (-β * w X)))) ∧
      Tendsto (fun X => 1 - (S₀ * exp (-β * w X)) / S₀)
        (cocompact Plane) (𝓝 (1 - exp (-β * vStar)))

end WantedExt.Biology.SpatialSIRSpreadingWanted
