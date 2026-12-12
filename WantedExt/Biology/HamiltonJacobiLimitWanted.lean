/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.ViscositySolution.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process
open MathlibExt.Analysis.ViscositySolution
open scoped ENNReal NNReal

/-- The trait space, the circle `ℝ/ℤ`, with its quotient metric. -/
abbrev Trait := AddCircle (1 : ℝ)

/-- Population counts on a grid of positive integral cardinality. -/
abbrev Population (m : ℕ+) := Fin (m : ℕ) → ℕ

/-- Clone births, deaths, and ordered parent–mutant pairs. -/
abbrev Event (m : ℕ+) := Fin (m : ℕ) ⊕ (Fin (m : ℕ) ⊕ (Fin (m : ℕ) × Fin (m : ℕ)))

/-- Grid spacing, so its reciprocal is the positive integer `m`. -/
noncomputable def spacing (m : ℕ+) : ℝ := 1 / (m : ℝ)

/-- The trait `i/m` (mod 1) of grid vertex `i < m`. -/
noncomputable def trait (m : ℕ+) (i : Fin (m : ℕ)) : Trait :=
  ((i : ℝ) * spacing m : ℝ)

/-- Event successors; a mutant birth increments the offspring coordinate. -/
def successor (m : ℕ+) (e : Event m) (n : Population m) : Population m :=
  match e with
  | .inl i => Function.update n i (n i + 1)
  | .inr (.inl i) => Function.update n i (n i - 1)
  | .inr (.inr ij) => Function.update n ij.2 (n ij.2 + 1)

/-- Total population event rates at a population `n`, with `x_i = i/m` the trait of vertex `i`:
the positive parts of `n_i b(x_i)` for a clonal birth at `i`, of `n_i d(x_i)` for a death at
`i`, and of `n_i p(x_i) (1/m) log K G(c(x_i - x_j) log K)` for a mutant birth with parent `i`
and mutant `j`, where `c(y)` is the representative of `y ∈ ℝ/ℤ` in `[-1/2, 1/2)`. The positive
parts leave the rates unchanged when `b`, `d`, `p` and `G` are nonnegative. -/
noncomputable def eventRate (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (e : Event m) (n : Population m) : ℝ :=
  max 0 (match e with
    | .inl i => (n i : ℝ) * b (trait m i)
    | .inr (.inl i) => (n i : ℝ) * d (trait m i)
    | .inr (.inr ij) =>
        (n ij.1 : ℝ) * p (trait m ij.1) * spacing m * Real.log K *
          G (((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)))
            (trait m ij.1 - trait m ij.2)).val * Real.log K))

/-- The law of the population after the next event: from a population of positive total event
rate, an event is chosen with probability proportional to its rate and the population moves
to that event's successor; from a population of total rate `0`, the point mass at it. -/
noncomputable def jumpKernel (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) :
    Population m → PMF (Population m) :=
  EventJumpHold.jumpPMF (eventRate K m b d p G) (successor m)
    (fun _ _ => le_max_left _ _)

/-- Noise for the jump–hold construction: a sequence of steps, each a map of population states
paired with a real clock value. -/
abbrev Noise (m : ℕ+) := ℕ → (Population m → Population m) × ℝ

/-- The birth–death–mutation population path started at `n` and driven by the steps `ξ`: the
path holds each state for the current step's clock divided by the state's total event rate
(divided by `1` when that rate is `0`), then moves to the image of the state under the step's
map, and the next step follows. At and after explosion the path takes the initial state `n`;
the theorem also asserts almost-sure nonexplosion. -/
noncomputable def populationPath (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n : Population m) (ξ : Noise m) (s : ℝ) : Population m :=
  JumpHold.path (EventJumpHold.holdRate (eventRate K m b d p G)) n ξ s

/-- The log-scale exponent `log n / log K` of a count `n > 0`, so that `n = K^exponent` when
`K ≥ 2`, and `0` when `n = 0`. -/
noncomputable def exponent (K n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.log n / Real.log K

/-- Periodic linear interpolation: the final vertex is connected to vertex zero. -/
noncomputable def interpolate (m : ℕ+) (v : Fin (m : ℕ) → ℝ) (x : Trait) : ℝ :=
  let r := ((AddCircle.equivIco (1 : ℝ) 0) x).val * (m : ℝ)
  let j := Nat.floor r
  let i : Fin (m : ℕ) := ⟨j % m, Nat.mod_lt _ m.pos⟩
  let next : Fin (m : ℕ) := ⟨(j + 1) % m, Nat.mod_lt _ m.pos⟩
  (1 - (r - j)) * v i + (r - j) * v next

/-- J1 distance for continuous-function-valued paths, using one common increasing time
change for all traits. Spatial distance is the uniform metric on continuous maps. -/
noncomputable def pathEDist (T : ℝ) (f g : Set.Icc (0 : ℝ) T → C(Trait, ℝ)) : ℝ≥0∞ :=
  ⨅ φ : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T,
    max (⨆ t, edist (φ t) t) (⨆ t, edist (f t) (g (φ t)))

/-- The time–space Hamiltonian `D_t - (b(x) - d(x) + p(x) ∫ G(h) exp(h D_x) dh)` at a point
`(t, x)`, where `D_t` and `D_x` are the time and space components of the gradient `D`, with
the positive gradient sign. -/
noncomputable def hamiltonian (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (z : ℝ × ℝ) (_ : ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ) : ℝ :=
  D (1, 0) - (b (z.2 : Trait) - d (z.2 : Trait) +
    p (z.2 : Trait) * ∫ h : ℝ, G h * Real.exp (h * D (0, 1)))

/-- Periodic spatial lift of a finite-horizon path. Values outside the time interval
are totalized to zero and are never tested by the viscosity predicate. -/
noncomputable def liftPath (T : ℝ) (β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)))
    (z : ℝ × ℝ) : ℝ :=
  if ht : z.1 ∈ Set.Icc (0 : ℝ) T then β ⟨z.1, ht⟩ (z.2 : Trait) else 0

/-- Lipschitz viscosity solution on a finite horizon with the specified initial value.
The existing viscosity API is applied to the periodic lift on the open time strip. -/
def IsLimitSolution (T : ℝ) (hT : 0 < T) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (β₀ : C(Trait, ℝ)) (β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ))) : Prop :=
  β ⟨0, ⟨le_rfl, hT.le⟩⟩ = β₀ ∧
  (∃ L : ℝ≥0, LipschitzWith L
    (fun z : Set.Icc (0 : ℝ) T × Trait => β z.1 z.2)) ∧
  IsViscositySolution (hamiltonian b d p G)
    {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 T} (liftPath T β)

/-- **Hamilton–Jacobi limit of log-scale subpopulation sizes.** Under Assumptions 2.1
and 2.2, if the interpolated initial exponents converge in probability, uniformly on `ℝ/ℤ`, to
a deterministic continuous function `β₀`, then periodic interpolations of the
birth–death–mutation exponents converge in probability in `D([0,T], C(ℝ/ℤ))` to the unique
Lipschitz viscosity solution of
`∂t β = b - d + p * ∫ h, G(h) exp(h ∂x β)`, with initial value `β₀`, for every `T > 0`.
J1 convergence is written explicitly as vanishing probabilities of `pathEDist` threshold
events, together with almost-sure càdlàg paths. The interpolation binder is fixed at every
point by the displayed periodic formula, not by a convergence assumption.

The index `k` represents `K = k + 2`, omitting only irrelevant small population scales.
Initial populations may be random and are independent of the jump–hold noise for each `K`;
no independence across `K` is assumed. Nonnegative coefficients and the precise two-sided
tail monotonicity are the source's Assumption 2.1. The kernel is evaluated at parent minus
mutant as in the source's drift computations, so the limiting exponential has positive sign;
the source's opposite sign in its model display is not used.

Source: N. Champagnat, S. Méléard, S. Mirrahimi and V. C. Tran, "Filling the gap between
individual-based evolutionary models and Hamilton-Jacobi equations", Journal de l'École
polytechnique — Mathématiques 10 (2023), 1247–1275, https://doi.org/10.5802/jep.244;
arXiv:2205.00770, Assumptions 2.1–2.2 and Theorem 2.3 (Theorems 2.4–2.5 support the proof). -/
public theorem_wanted tendsto_interpolated_exponents
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (β₀ : C(Trait, ℝ))
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hnonneg : ∀ x, 0 ≤ b x ∧ 0 ≤ d x ∧ 0 ≤ p x)
    (hsupercritical : ∀ x, d x < b x ∧ 0 < p x)
    (hG : Continuous G ∧ (∀ h, 0 ≤ G h) ∧ (∫ h : ℝ, G h) = 1)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    (htails : ∃ R : ℝ, 0 < R ∧ MonotoneOn G (Set.Iic (-R)) ∧
      AntitoneOn G (Set.Ici R))
    (hinitialMeasurable : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hindependent : ∀ k, IndepFun (n₀ k) (ξ k) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (hsizeMesh : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₂ < a₁ ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ i, ((k + 2 : ℕ) : ℝ) ^ a₁ ≤ (n₀ k ω i : ℝ)) ∧
      Tendsto (fun k => ((k + 2 : ℕ) : ℝ) ^ (-a₂ / 4) / spacing (m k)) atTop (𝓝 0) ∧
      Tendsto (fun k => spacing (m k) * Real.log (k + 2)) atTop (𝓝 0))
    (hdiscreteLip : ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun k => P {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
        A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
          dist (trait (m k) i) (trait (m k) j)}) atTop (𝓝 0))
    (hinitial : TendstoInMeasure P (fun k ω => B k ω 0) atTop (fun _ => β₀)) :
    (∀ k, ∀ᵐ ω ∂P, Tendsto
      (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G))
        (n₀ k ω) (ξ k ω)) atTop atTop) ∧
    ∀ T : ℝ, ∀ hT : 0 < T,
      (∀ k, ∀ᵐ ω ∂P, IsCadlag (fun t : Set.Icc (0 : ℝ) T => B k ω t)) ∧
      ∃ β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
        IsLimitSolution T hT b d p G β₀ β ∧
        (∀ γ : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
          IsLimitSolution T hT b d p G β₀ γ → γ = β) ∧
        (∀ k ε, NullMeasurableSet {ω | ε ≤ pathEDist T (fun t => B k ω t) β} P) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto
          (fun k => P {ω | ε ≤ pathEDist T (fun t => B k ω t) β}) atTop (𝓝 0))

end WantedExt.Biology.HamiltonJacobiLimitWanted
