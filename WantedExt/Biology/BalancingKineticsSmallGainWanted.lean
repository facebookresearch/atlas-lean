/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Small gain for generalized balancing kinetics -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace WantedExt.Biology.BalancingKineticsSmallGainWanted

/-- Positive-definite scalar functions on the nonnegative half-line (class `P`). -/
def PositiveDefinite (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ f 0 = 0 ∧ ∀ s : ℝ, 0 < s → 0 < f s

/-- Class `K`: continuous, positive definite, and strictly increasing. -/
def ClassK (f : ℝ → ℝ) : Prop :=
  PositiveDefinite f ∧ StrictMonoOn f (Ici 0)

/-- Class `K∞`: unbounded class `K` functions. -/
def ClassKInfinity (f : ℝ → ℝ) : Prop :=
  ClassK f ∧ Tendsto f atTop atTop

/-- Input gains may also vanish identically on the nonnegative half-line. -/
def ClassKOrZero (f : ℝ → ℝ) : Prop :=
  ClassK f ∨ ∀ s : ℝ, 0 ≤ s → f s = 0

/-- Class `KL`, with nonincreasing time sections tending to zero. -/
def ClassKL (b : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → ClassK (fun s => b s t)) ∧
    ∀ s : ℝ, 0 ≤ s → AntitoneOn (b s) (Ici 0) ∧ Tendsto (b s) atTop (𝓝 0)

/-- The nonnegative orthant; the finite-dimensional state space uses the sup norm. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Measurable, nonnegative inputs that are essentially bounded on every finite horizon. -/
def AdmissibleInput (n : ℕ) (w : ℝ → Fin n → ℝ) : Prop :=
  Measurable w ∧ (∀ t : ℝ, 0 ≤ t → w t ∈ orthant n) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ r : ℝ, 0 ≤ r ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖w t‖ ≤ r

/-- Integral solution semantics, including absolute continuity via an integrable field.
No differentiability of the input is required. -/
def IsSolutionOn (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (w x : ℝ → Fin n → ℝ) (T : ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ orthant n) ∧
    (∀ i, IntervalIntegrable (fun t => F (x t) (w t) i) volume 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in 0..t, F (x s) (w s) i

/-- Every admissible input and nonnegative initial state have a global forward solution. -/
def ForwardComplete (n : ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ w : ℝ → Fin n → ℝ, AdmissibleInput n w →
    ∀ x₀ ∈ orthant n, ∃ x : ℝ → Fin n → ℝ,
      x 0 = x₀ ∧ ∀ T : ℝ, 0 ≤ T → IsSolutionOn n F w x T

/-- Integral input-to-state stability, including forward completeness. -/
def IsIISS (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ForwardComplete n F ∧ ∃ b : ℝ → ℝ → ℝ, ∃ χ m : ℝ → ℝ,
    ClassKL b ∧ ClassKOrZero χ ∧ ClassKOrZero m ∧
      ∀ w x : ℝ → Fin n → ℝ, ∀ T : ℝ, 0 ≤ T →
        AdmissibleInput n w → IsSolutionOn n F w x T →
          ‖x T‖ ≤ b ‖x 0‖ T + χ (∫ t in 0..T, m ‖w t‖)

/-- An ISS estimate for inputs whose essential bound meets the specified threshold. -/
def HasISSBound (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (allowed : ℝ → Prop) : Prop :=
  ∃ b : ℝ → ℝ → ℝ, ∃ g : ℝ → ℝ, ClassKL b ∧ ClassKOrZero g ∧
    ∀ w x : ℝ → Fin n → ℝ, ∀ T : ℝ, 0 ≤ T →
      AdmissibleInput n w → IsSolutionOn n F w x T →
        ∀ r : ℝ, 0 ≤ r → allowed r →
          (∀ᵐ t ∂volume.restrict (Icc 0 T), ‖w t‖ ≤ r) →
            ‖x T‖ ≤ b ‖x 0‖ T + g r

/-- Strong iISS adds an ISS estimate below a positive input threshold. -/
def IsStronglyIISS (n : ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  IsIISS n F ∧ ∃ R : ℝ, 0 < R ∧ HasISSBound n F (fun r => r < R)

/-- ISS allows every finite input bound. -/
def IsISS (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  IsIISS n F ∧ HasISSBound n F (fun _ => True)

/-- Circular indexing, with offset zero at the distinguished coordinate. -/
def cyclic (n : ℕ) (hn : 0 < n) (k : Fin n) (r : ℕ) : Fin n :=
  ⟨(k.val + r) % n, Nat.mod_lt _ hn⟩

/-- Consumption and production between the two circular neighbors, extra loss, and input. -/
def field (n : ℕ) (hn : 0 < n)
    (η σ : Fin n → Fin n → (Fin n → ℝ) → ℝ) (θ κ : Fin n → ℝ → ℝ)
    (x w : Fin n → ℝ) (i : Fin n) : ℝ :=
  -η (cyclic n hn i (n - 1)) i x + σ i (cyclic n hn i (n - 1)) x -
    η (cyclic n hn i 1) i x + σ i (cyclic n hn i 1) x - θ i (x i) + κ i (w i)

/-- Weight at coordinate `k + 1 + r`; the weight at `k + 1` is the empty product, one. -/
noncomputable def weight (n : ℕ) (hn : 0 < n) (ℓ : Fin n → Fin n → ℝ)
    (k : Fin n) (r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r,
    Real.sqrt (ℓ (cyclic n hn k (j + 1)) (cyclic n hn k (j + 2)) /
      ℓ (cyclic n hn k (j + 2)) (cyclic n hn k (j + 1)))

/-- The linear certificate with coefficients in circular order starting at `k + 1`. -/
noncomputable def lyapunov (n : ℕ) (hn : 0 < n) (ℓ : Fin n → Fin n → ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, weight n hn ℓ k r.val * x (cyclic n hn k (r.val + 1))

/-- Demographic SIR with recruitment in the first input coordinate. -/
def sirField (β γ μ : ℝ) (x w : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then w 0 - μ * x 0 - β * x 1 * x 0
  else if i = 1 then β * x 1 * x 0 - (γ + μ) * x 1
  else γ * x 1 - μ * x 2

/-- Total susceptible, infected, and recovered population. -/
def sirTotal (x : Fin 3 → ℝ) : ℝ := x 0 + x 1 + x 2

/-- Proper Lyapunov bounds and a dissipation inequality, with the specified decay class. -/
def IsLyapunov (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (decayClass : (ℝ → ℝ) → Prop) : Prop :=
  ∃ a₁ a₂ a s : ℝ → ℝ,
    ClassKInfinity a₁ ∧ ClassKInfinity a₂ ∧ decayClass a ∧ ClassKOrZero s ∧
      ContDiff ℝ 1 V ∧ ∀ x ∈ orthant n,
        a₁ ‖x‖ ≤ V x ∧ V x ≤ a₂ ‖x‖ ∧
          ∀ w ∈ orthant n, (fderiv ℝ V x) (F x w) ≤ -a (V x) + s ‖w‖

/-- Ito's small-gain theorem for generalized balancing kinetics: the two-cycle and
circular-product inequalities imply iISS. Class `K` losses give strong iISS, and class
`K∞` losses give ISS. The displayed linear certificate has positive coefficients and
satisfies the weighted-loss dissipation inequality, with the corresponding decay class.

Inputs are measurable and locally essentially bounded, as in Section 2 and equation (6).
The sup norm is used in place of the equivalent Euclidean norm. The number of coordinates
is positive. Edge gains are positive here to make the ratios in (10) and (12) defined;
this is the domain of the displayed weight formula, rather than totalized division at
zero. Production rates may vanish, using positive conversion upper bounds. The source's
zero-gain convention and Remark 1 require a separate limiting formulation.

The final clause records the SIR application with unit gains, losses `θ i s = μ * s`, and
input responses `κ 0 s = s`, `κ 1 s = κ 2 s = 0`. Its certificate is `S + I + R`, and
recovery transfers population to the third coordinate. The source assumes positive
contact, recovery, and death parameters `β`, `γ`, and `μ`.
The input response needs only class `K` regularity or the zero function, as in the source;
local Lipschitz regularity is imposed on the state-dependent rate and loss functions.

Source: Hiroshi Ito, "Interpreting models of infectious diseases in terms of integral
input-to-state stability", Theorem 1, equations (6)–(12), and Section 5 "SIR Model",
https://doi.org/10.48550/arXiv.2004.02552; Mathematics of Control, Signals, and Systems
32 (2020), 611–631, https://doi.org/10.1007/s00498-020-00272-w. -/
public theorem_wanted isIISS_of_balancing_smallGain
    (n : ℕ) (hn : 0 < n)
    (η σ : Fin n → Fin n → (Fin n → ℝ) → ℝ) (θ κ : Fin n → ℝ → ℝ)
    (ℓ : Fin n → Fin n → ℝ)
    (hη : ∀ i j, j = cyclic n hn i (n - 1) ∨ j = cyclic n hn i 1 →
      LocallyLipschitzOn (orthant n) (η j i) ∧ ∀ x ∈ orthant n, 0 ≤ η j i x)
    (hσ : ∀ i j, j = cyclic n hn i (n - 1) ∨ j = cyclic n hn i 1 →
      LocallyLipschitzOn (orthant n) (σ j i) ∧ ∀ x ∈ orthant n, 0 ≤ σ j i x)
    (hθ : ∀ i, LocallyLipschitzOn (Ici 0) (θ i) ∧ PositiveDefinite (θ i))
    (hκ : ∀ i, ClassKOrZero (κ i))
    (hboundary : ∀ x ∈ orthant n, ∀ i, x i = 0 →
      η (cyclic n hn i (n - 1)) i x = 0 ∧ η (cyclic n hn i 1) i x = 0)
    (hgain : ∀ i j, j = cyclic n hn i (n - 1) ∨ j = cyclic n hn i 1 → 0 < ℓ i j)
    (hconversion : ∀ i j, j = cyclic n hn i (n - 1) ∨ j = cyclic n hn i 1 →
      ∀ x ∈ orthant n, σ i j x ≤ ℓ i j * η i j x)
    (htwoCycle : ∀ i, ℓ i (cyclic n hn i 1) * ℓ (cyclic n hn i 1) i ≤ 1)
    (k : Fin n)
    (hcycle : ℓ k (cyclic n hn k 1) * ℓ (cyclic n hn k 1) k ≤
        ∏ i : Fin n, ℓ i (cyclic n hn i 1) / ℓ (cyclic n hn i 1) i)
    (hcycle' : (∏ i : Fin n, ℓ i (cyclic n hn i 1) / ℓ (cyclic n hn i 1) i) ≤
        1 / (ℓ k (cyclic n hn k 1) * ℓ (cyclic n hn k 1) k)) :
    IsIISS n (field n hn η σ θ κ) ∧
      IsLyapunov n (field n hn η σ θ κ) (lyapunov n hn ℓ k) PositiveDefinite ∧
      (∀ r : Fin n, 0 < weight n hn ℓ k r.val) ∧
      (∀ x ∈ orthant n, ∀ w ∈ orthant n,
        (fderiv ℝ (lyapunov n hn ℓ k) x) (field n hn η σ θ κ x w) ≤
          ∑ r : Fin n, weight n hn ℓ k r.val *
            (-θ (cyclic n hn k (r.val + 1)) (x (cyclic n hn k (r.val + 1))) +
              κ (cyclic n hn k (r.val + 1)) (w (cyclic n hn k (r.val + 1))))) ∧
      ((∀ i, ClassK (θ i)) → IsStronglyIISS n (field n hn η σ θ κ) ∧
        IsLyapunov n (field n hn η σ θ κ) (lyapunov n hn ℓ k) ClassK) ∧
      ((∀ i, ClassKInfinity (θ i)) → IsISS n (field n hn η σ θ κ) ∧
        IsLyapunov n (field n hn η σ θ κ) (lyapunov n hn ℓ k) ClassKInfinity) ∧
      (∀ β γ μ : ℝ, 0 < β → 0 < γ → 0 < μ →
        IsISS 3 (sirField β γ μ) ∧
          IsLyapunov 3 (sirField β γ μ) sirTotal ClassKInfinity)

end WantedExt.Biology.BalancingKineticsSmallGainWanted
