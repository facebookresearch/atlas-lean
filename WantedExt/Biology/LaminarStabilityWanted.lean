/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.LaminarPatternsWanted
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Stability of laminar patterns via the quotient spectral radius -/

@[expose] public section

namespace WantedExt.Biology.LaminarStabilityWanted

open WantedExt.Biology.LaminarPatternsWanted
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-- A solution on nonnegative time, with the right derivative at time zero. -/
def IsForwardSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (z : ℝ → E) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (F t (z t)) (Set.Ici 0) t

/-- An equilibrium is Lyapunov stable and attracts a neighborhood of initial states.
Every initial state in the attracting neighborhood has a solution for all nonnegative time. -/
def LocallyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (e : E) : Prop :=
  F e = 0 ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ → E, IsForwardSolution (fun _ x => F x) z →
        dist (z 0) e < δ →
        ∀ t ∈ Set.Ici (0 : ℝ), dist (z t) e < ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : E, dist x e < δ →
      (∃ z : ℝ → E, IsForwardSolution (fun _ y => F y) z ∧ z 0 = x) ∧
      ∀ z : ℝ → E, IsForwardSolution (fun _ y => F y) z → z 0 = x →
        Filter.Tendsto z Filter.atTop (nhds e))

/-- Monotone SISO dynamics with increasing scalar input and decreasing scalar output,
ordered by the state cone, as in Moore, Dale and Woolley, Definition 2.3. -/
def IsMonotoneSISO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : PointedCone ℝ E) (f : E × ℝ → E) (h : E → ℝ) : Prop :=
  (∀ x y : E, y - x ∈ K → h y ≤ h x) ∧
    ∀ (u v : ℝ → ℝ) (x y : ℝ → E), Continuous u → Continuous v →
      IsForwardSolution (fun t z => f (z, u t)) x →
      IsForwardSolution (fun t z => f (z, v t)) y →
      y 0 - x 0 ∈ K → (∀ t ∈ Set.Ici (0 : ℝ), u t ≤ v t) →
      ∀ t ∈ Set.Ici (0 : ℝ), y t - x t ∈ K

/-- A zero-initial-state, finite-horizon L₂ gain bound. It is applied below to the
linearization at a representative equilibrium, with gain equal to the absolute dc gain. -/
def HasL2GainBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × ℝ → E) (h : E → ℝ) (q : ℝ) : Prop :=
  ∀ (u : ℝ → ℝ) (z : ℝ → E), Continuous u →
    IsForwardSolution (fun t x => f (x, u t)) z → z 0 = 0 →
    ∀ τ : ℝ, 0 ≤ τ →
      (∫ t in (0 : ℝ)..τ, (h (z t)) ^ 2) ≤ q ^ 2 * ∫ t in (0 : ℝ)..τ, (u t) ^ 2

/-- A heterogeneous laminar equilibrium of the periodic, cell-type-weighted bilayer is
locally asymptotically stable when the displayed quotient spectral radius is less than one.
The criterion is equivalent to the polynomial inequality together with the trace bound.

The state cone is convex, contains zero, and is salient (geometrically pointed). The cells
are monotone SISO systems with decreasing output. Their constant-input linearizations are
internally asymptotically stable and have the stated L₂ bounds and dc-gain identities;
these make explicit the independently stable cell assumption in the source's gain argument
(Definition 2.3, equations (2.15)--(2.17), and Theorems 2.1 and 2.3). Stability concerns
all perturbations of the full network, not just perturbations constant on each layer.
The equilibrium is supplied using the companion module's definitions; its existence theorem
is not assumed. Zero same-type neighbor count is allowed.

The remaining clauses are algebraic refinements of this criterion: the corrected
existence-to-side-bound implication, its quadratic formulation, the sufficient comparison
with the larger representative gain, the implication to the gain-product bound, and the
checkerboard reduction, under which, with no same-type neighbors, the criterion is
equivalent to the gain-product bound for the representative gains. For positive same-type
neighbor count, the final clause supplies independent positive gains with product less than
one for which the quotient criterion fails. The corrected corollary assumes the displayed
bound on the sum of gains.

Sources: J. W. Moore, T. C. Dale, T. E. Woolley, "Algebraic framework for determining
laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries",
arXiv:2104.12142 (2021), Theorem 3.2 and subsequent discussion,
https://doi.org/10.48550/arXiv.2104.12142; published as "Polarity-driven laminar pattern
formation by lateral-inhibition in 2D and 3D bilayer geometries", IMA Journal of Applied
Mathematics (2022), https://doi.org/10.1093/imamat/hxac011. -/
public theorem_wanted laminar_steadyState_stable_of_quotient_gain
    (A : Type*) [Fintype A] [AddCommGroup A]
    (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (hconnected : G.Connected)
    (hperiodic : ∀ (a : A) (i j : A × Bool),
      G.Adj (a + i.1, i.2) (a + j.1, j.2) ↔ G.Adj i j)
    (n₁ n₂ : ℕ) (hn₂ : 0 < n₂)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hweight : 0 < n₁ * w₁ + n₂ * w₂)
    (hneighbors : ∀ i : A × Bool,
      ((G.neighborFinset i).filter (fun j => j.2 = i.2)).card = n₁ ∧
      ((G.neighborFinset i).filter (fun j => j.2 ≠ i.2)).card = n₂)
    (hequitable : IsEquitableColoring G Prod.snd)
    (hbipartite : (G.map Prod.snd).IsBipartite)
    (d : ℕ) (f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) (h : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (K : PointedCone ℝ (Fin d → ℝ)) (hK : K.toConvexCone.Salient)
    (hmonotone : IsMonotoneSISO K f h)
    (S : ℝ → (Fin d → ℝ)) (T : ℝ → ℝ)
    (hS : ∀ u ∈ Set.Ici (0 : ℝ), f (S u, u) = 0)
    (hT : ∀ u ∈ Set.Ici (0 : ℝ), T u = h (S u))
    (hregular : ContDiffOn ℝ 1 T (Set.Ici 0))
    (hpositive : ∀ u ∈ Set.Ici (0 : ℝ), 0 < T u)
    (hbounded : BddAbove (T '' Set.Ici 0))
    (hdecreasing : AntitoneOn T (Set.Ici 0))
    (uB uL : ℝ) (huB : 0 < uB) (huL : 0 < uL)
    (hheterogeneous : S uB ≠ S uL)
    (hequilibrium : ∀ i : A × Bool,
      weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i =
        (if i.2 then uL else uB) ∧
      f (laminarState (S uL) (S uB) i,
        weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i) = 0)
    (qB qL : ℝ) (hqB : 0 < qB) (hqL : 0 < qL)
    (hdcB : qB = |deriv T uB|) (hdcL : qL = |deriv T uL|)
    (hcell : ∀ c : Bool,
      let u := if c then uL else uB
      let q := if c then qL else qB
      LocallyAsymptoticallyStable
        (fun z : Fin d → ℝ => fderiv ℝ f (S u, u) (z, 0)) 0 ∧
      HasL2GainBound (fun p => fderiv ℝ f (S u, u) p) (fderiv ℝ h (S u)) q) :
    let Nw : ℝ := n₁ * w₁ + n₂ * w₂
    let a : ℝ := n₁ * w₁ / Nw
    let b : ℝ := n₂ * w₂ / Nw
    let ρ : ℝ :=
      (n₁ * w₁ * (qB + qL) +
        Real.sqrt ((n₁ * w₁ * (qB - qL)) ^ 2 +
          (2 * n₂ * w₂ * Real.sqrt (qB * qL)) ^ 2)) / (2 * Nw)
    (ρ < 1 → LocallyAsymptoticallyStable
      (fun x : A × Bool → (Fin d → ℝ) =>
        fun i => f (x i, weightedInput G n₁ n₂ w₁ w₂ h x i))
      (laminarState (S uL) (S uB))) ∧
    (ρ < 1 ↔ qB * qL * (b ^ 2 - a ^ 2) + a * (qB + qL) < 1 ∧
      a * (qB + qL) < 2) ∧
    (∀ uStar : ℝ, 0 ≤ uStar → uStar = T uStar →
      1 < |deriv T uStar| →
      qB + qL ≤ 2 + 2 * (|deriv T uStar| + 1) / (|deriv T uStar| - 1) →
      0 < n₁ →
      w₁ < ((|deriv T uStar| - 1) / (|deriv T uStar| + 1)) *
        (w₂ / ((n₁ : ℝ) / (n₂ : ℝ))) →
      2 < qB + qL →
      w₁ < (2 / (qB + qL - 2)) * (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) ∧
    (0 < n₁ → 2 < qB + qL →
      (ρ < 1 ↔
        0 < (qB - 1) * (qL - 1) * (n₁ * w₁) ^ 2 +
          (2 - qB - qL) * (n₁ * w₁) * (n₂ * w₂) +
          (1 - qB * qL) * (n₂ * w₂) ^ 2 ∧
        w₁ < (2 / (qB + qL - 2)) * (w₂ / ((n₁ : ℝ) / (n₂ : ℝ))))) ∧
    (qL < qB → a < b → qB * ((b ^ 2 - a ^ 2) * qB + 2 * a) < 1 → ρ < 1) ∧
    (qL < qB → a < b → qB < 1 →
      qB * ((b ^ 2 - a ^ 2) * qB + 2 * a) < 1) ∧
    (ρ < 1 → qB * qL < 1) ∧
    (n₁ = 0 → (ρ < 1 ↔ qB * qL < 1)) ∧
    (0 < n₁ → ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p * q < 1 ∧
      ¬ (n₁ * w₁ * (p + q) +
        Real.sqrt ((n₁ * w₁ * (p - q)) ^ 2 +
          (2 * n₂ * w₂ * Real.sqrt (p * q)) ^ 2)) / (2 * Nw) < 1)

end WantedExt.Biology.LaminarStabilityWanted
