/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Stationarity of zig-zag processes on hybrid spaces

The modes index open Euclidean domains. The process moves at a sign-vector velocity, flips
one coordinate at a time at the canonical rates, and jumps from an outward boundary state to
an inward one. We specify its transition law by first-event kernels: one records a jump and
the remaining time, and the other records the terminal position if there is no further event.
Composing these kernels and summing over the number of events specifies the full transition law,
not just the action of the extended generator on test functions.

Source: J. Koskela, *Zig-zag sampling for discrete structures and non-reversible phylogenetic
MCMC*, J. Comput. Graph. Stat. 31 (2022), 684–694, doi:10.1080/10618600.2022.2032722;
Theorem 1 in Section 2 of the preprint arXiv:2004.08807.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory.HybridZigZag

noncomputable section

/-- Euclidean positions in dimension `d`. -/
abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Sign velocities; `true` stands for `+1` and `false` for `-1`. -/
abbrev Velocity (d : ℕ) := Fin d → Bool

/-- The ambient mode, position and velocity coordinates. Kernels on this space are only
prescribed on the indicated subsets of physically admissible states. -/
abbrev State (M : Type*) (d : ℕ) := M × Position d × Velocity d

variable {M : Type*} {d : ℕ}

/-- The real value of a velocity sign. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The Euclidean velocity of a sign vector. -/
def velocityVector (v : Velocity d) : Position d := WithLp.toLp 2 (sign ∘ v)

/-- Free flight: only the position changes. -/
def flight (a : State M d) (t : ℝ≥0) : State M d :=
  (a.1, a.2.1 + (t : ℝ) • velocityVector a.2.2, a.2.2)

/-- Flip one velocity coordinate, leaving the mode and position unchanged. -/
def flip (i : Fin d) (a : State M d) : State M d :=
  (a.1, a.2.1, Function.update a.2.2 i (!(a.2.2 i)))

/-- Reverse every velocity coordinate, leaving the mode and position unchanged. -/
def reverse (a : State M d) : State M d := (a.1, a.2.1, fun i => !(a.2.2 i))

/-- At a regular boundary point, the open stratum is locally below a Lipschitz graph over
its tangent hyperplane. In coordinates centered at `x`, the height function has derivative
zero there and `n` is the outward unit normal. The height function is evaluated only on
vectors in the tangent hyperplane. -/
def IsRegularBoundaryPoint (U : Set (Position d)) (x n : Position d) : Prop :=
  x ∈ frontier U ∧ ‖n‖ = 1 ∧
    ∃ (r : ℝ) (_ : 0 < r) (C : ℝ≥0) (g : Position d → ℝ),
      LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : Position d →L[ℝ] ℝ) 0 ∧
        ∀ y ∈ Metric.ball x r,
          y ∈ U ↔ ⟪y - x, n⟫ < g (y - x - ⟪y - x, n⟫ • n)

/-- The non-corner part of a stratum boundary, including only points with a tangent plane. -/
def regularBoundary (U : Set (Position d)) : Set (Position d) :=
  {x | ∃ n, IsRegularBoundaryPoint U x n}

variable (U : M → Set (Position d)) (normal : M → Position d → Position d)

/-- The component of the velocity along the outward normal. -/
def normalSpeed (a : State M d) : ℝ := ⟪velocityVector a.2.2, normal a.1 a.2.1⟫

/-- Outward states on the regular stratum boundaries. -/
def exitStates : Set (State M d) :=
  {a | a.2.1 ∈ regularBoundary (U a.1) ∧ 0 < normalSpeed normal a}

/-- Inward states on the regular stratum boundaries. -/
def entryStates : Set (State M d) :=
  {a | a.2.1 ∈ regularBoundary (U a.1) ∧ normalSpeed normal a < 0}

/-- The process starts in a stratum interior or at an inward boundary state. -/
def admissibleStates : Set (State M d) :=
  {a | a.2.1 ∈ U a.1} ∪ entryStates U normal

/-- First positive time at which the straight flight leaves the open stratum. If it never
leaves, the time is infinite. -/
def exitTime (a : State M d) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 0 < s) (_ : (flight a s).2.1 ∉ U a.1), (s : ℝ≥0∞)

/-- Inward states whose next free flight either never exits or avoids the singular part
of the boundary at its first exit. -/
def cornerFreeEntryStates : Set (State M d) :=
  entryStates U normal ∩
    {a | exitTime U a = ∞ ∨ (flight a (exitTime U a).toNNReal).2.1 ∈ regularBoundary (U a.1)}

variable (ρ : M → Position d → ℝ)

/-- The density on the hybrid space including the uniform sign velocity. -/
def density (a : State M d) : ℝ := ρ a.1 a.2.1 / (2 : ℝ) ^ d

/-- Canonical rate of flipping coordinate `i`: the positive part of minus the partial
log-density derivative times the velocity in that coordinate. -/
def flipRate (i : Fin d) (a : State M d) : ℝ :=
  max 0 (-sign (a.2.2 i) *
    fderiv ℝ (fun x => Real.log (ρ a.1 x)) a.2.1 (EuclideanSpace.single i 1))

/-- Lebesgue measure on nonnegative time, transported by the subtype inclusion. -/
def timeVolume : Measure ℝ≥0 := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

open Classical in
/-- Survival against coordinate flips along a flight up to time `t` or the first exit,
whichever is earlier. An infinite cumulative rate gives survival zero. -/
def survival (a : State M d) (t : ℝ≥0) : ℝ≥0∞ :=
  let H := ∫⁻ s in Ioc 0 t ∩ {s | (s : ℝ≥0∞) < exitTime U a},
    ENNReal.ofReal (∑ i, flipRate ρ i (flight a s)) ∂timeVolume
  if H = ∞ then 0 else ENNReal.ofReal (Real.exp (-H.toReal))

variable [MeasurableSpace M]

open Classical in
/-- The subprobability law of the first event within time `t`, recording the remaining
time and the new state. An interior flip has density `survival * flipRate`. If no flip
precedes a finite exit within the time budget, `Q` supplies the new boundary state.
The extension of `Q` off the regular outward boundary specifies a convention for
exceptional hits. -/
def firstEventLaw (Q : Kernel (State M d) (State M d)) (t : ℝ≥0) (a : State M d) :
    Measure (ℝ≥0 × State M d) :=
  (∑ i : Fin d,
    ((timeVolume.restrict (Ioc 0 t ∩ {s | (s : ℝ≥0∞) < exitTime U a})).withDensity
      (fun s => survival U ρ a s * ENNReal.ofReal (flipRate ρ i (flight a s)))).map
      (fun s => (t - s, flip i (flight a s)))) +
    (if exitTime U a ≤ (t : ℝ≥0∞) then
      let τ := (exitTime U a).toNNReal
      survival U ρ a τ • (Q (flight a τ)).map (fun b => (t - τ, b))
    else 0)

/-- The subprobability law of the terminal state if no event occurs by time `t`.
An exit exactly at `t` counts as an event, so this branch uses a strict inequality. -/
def noEventLaw (t : ℝ≥0) (a : State M d) : Measure (State M d) :=
  if (t : ℝ≥0∞) < exitTime U a then survival U ρ a t • Measure.dirac (flight a t) else 0

/-- The expected number of events by time `t`, by the tail-sum formula. Iterating the
first-event kernel `J` gives the probability that the corresponding event occurs before
the time budget is exhausted. -/
def expectedEventCount (J : Kernel (ℝ≥0 × State M d) (ℝ≥0 × State M d))
    (t : ℝ≥0) (a : State M d) : ℝ≥0∞ :=
  ∑' n : ℕ, (J ^ (n + 1)) (t, a) univ

/-- The time-`t` transition kernel, decomposed by the exact number of events before the
terminal no-event flight. The input state is paired with the initial time budget `t`. -/
def transition (J : Kernel (ℝ≥0 × State M d) (ℝ≥0 × State M d))
    (N : Kernel (ℝ≥0 × State M d) (State M d)) (t : ℝ≥0) : Kernel (State M d) (State M d) :=
  Kernel.sum (fun n : ℕ => N ∘ₖ (J ^ n)) ∘ₖ
    Kernel.deterministic (fun a : State M d => (t, a)) (measurable_const.prodMk measurable_id)

variable [Fintype M]

/-- The target law gives each stratum its density against volume and each sign vector
weight `1 / 2 ^ d`. It charges no boundary states. -/
def target : Measure (State M d) :=
  ∑ m : M, ∑ v : Velocity d,
    (((volume : Measure (Position d)).restrict (U m)).withDensity
      (fun x => ENNReal.ofReal (density ρ (m, x, v)))).map (fun x => (m, x, v))

/-- Surface measure on outward boundary states, with counting measure in each discrete
coordinate and `(d - 1)`-dimensional Hausdorff measure in position. -/
def exitSurfaceMeasure : Measure (State M d) :=
  ∑ m : M, ∑ v : Velocity d,
    ((μH[((d - 1 : ℕ) : ℝ)] : Measure (Position d)).restrict
      {x | (m, x, v) ∈ exitStates U normal}).map (fun x => (m, x, v))

/-- Skew detailed balance in measurable rectangles: after weighting surface measure by the
target density, the joint measure of exit and entry is invariant under swapping the two states
and reversing both velocities. The normal speed is not included in this weight. -/
def IsSkewDetailedBalance (Q : Kernel (State M d) (State M d)) : Prop :=
  let σ := (exitSurfaceMeasure U normal).withDensity (ENNReal.ofReal ∘ density ρ)
  ∀ A B : Set (State M d), MeasurableSet A → MeasurableSet B →
    (∫⁻ a in A, Q a B ∂σ) = ∫⁻ a in reverse ⁻¹' B, Q a (reverse ⁻¹' A) ∂σ

/-- **Stationarity of zig-zag processes on hybrid discrete–continuous spaces**
(Koskela, preprint Theorem 1). On finitely many open strata with piecewise Lipschitz boundaries,
let the positive interior density be `C¹` with the indicated boundary traces. At regular exits,
assume the boundary kernel has compactly supported laws on inward states, satisfies skew
detailed balance, and preserves the expected magnitude of the normal speed. For surface-almost
every exit state it does not send the process along a flight into a corner. If the expected
number of events in each bounded time interval is finite, then the normalized target law is
invariant under every transition of the hybrid zig-zag process.

The starting law in the invariance equation is the target itself, so its mode–position marginal
already has a density. The boundary values in the balance equation are interior traces. The
process is given as a Markov semigroup characterized by the first-event and no-event kernels;
this statement does not construct that semigroup. Its conclusion is equality of probability
measures at each time, not generator cancellation. The separate ergodicity criterion is not
part of this statement. -/
theorem_wanted stationarity_of_zig_zag_processes_on_hybrid_spaces
    [TopologicalSpace M] [DiscreteTopology M] [DiscreteMeasurableSpace M]
    (hOpen : ∀ m, IsOpen (U m))
    (hRegularMeasurable : ∀ m, MeasurableSet (regularBoundary (U m)))
    (hSingular : ∀ m, (μH[((d - 1 : ℕ) : ℝ)] : Measure (Position d))
      (frontier (U m) \ regularBoundary (U m)) = 0)
    (hNormal : ∀ m x, x ∈ regularBoundary (U m) →
      IsRegularBoundaryPoint (U m) x (normal m x))
    (hNormalMeasurable : ∀ m, Measurable (normal m))
    (hPositive : ∀ m x, x ∈ U m → 0 < ρ m x)
    (hSmooth : ∀ m, ContDiffOn ℝ 1 (ρ m) (U m))
    (hTrace : ∀ m x, x ∈ regularBoundary (U m) → ContinuousWithinAt (ρ m) (U m) x)
    [IsProbabilityMeasure (target U ρ)]
    (Q : Kernel (State M d) (State M d)) [IsMarkovKernel Q]
    (hCompact : ∀ a ∈ exitStates U normal, ∃ K, K ⊆ entryStates U normal ∧
      IsCompact K ∧ Q a Kᶜ = 0)
    (hCornerFree : ∀ᵐ a ∂exitSurfaceMeasure U normal, Q a (cornerFreeEntryStates U normal)ᶜ = 0)
    (hSkew : IsSkewDetailedBalance U normal ρ Q)
    (hFlux : ∀ a ∈ exitStates U normal,
      (∫ b, normalSpeed normal b ∂Q a) = -normalSpeed normal a)
    (J : Kernel (ℝ≥0 × State M d) (ℝ≥0 × State M d))
    (N : Kernel (ℝ≥0 × State M d) (State M d))
    (hJ : ∀ t, ∀ a ∈ admissibleStates U normal, J (t, a) = firstEventLaw U ρ Q t a)
    (hN : ∀ t, ∀ a ∈ admissibleStates U normal, N (t, a) = noEventLaw U ρ t a)
    (hJSupport : ∀ t, ∀ a ∈ admissibleStates U normal,
      J (t, a) (univ ×ˢ admissibleStates U normal)ᶜ = 0)
    (hFinite : ∀ t, ∀ a ∈ admissibleStates U normal, expectedEventCount J t a < ∞)
    [∀ t, IsMarkovKernel (transition J N t)]
    (hZero : transition J N 0 = Kernel.id)
    (hAdd : ∀ s t, transition J N (s + t) = transition J N t ∘ₖ transition J N s) :
    ∀ t, transition J N t ∘ₘ target U ρ = target U ρ

end

end ProbabilityTheory.HybridZigZag
