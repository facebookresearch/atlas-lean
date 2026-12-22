/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Probability.Independence.InfinitePi

/-!
# The contact process from its graphical representation

The contact process on a graph `G` with infection rate `λ > 0` is built from independent Poisson
clocks (Harris's graphical representation, as in R. Pemantle, *The contact process on trees*,
Ann. Probab. 20 (1992), §1): a rate-one clock at each vertex and a rate-`λ` clock on each oriented
edge `(u, v)`, an ordered pair of adjacent vertices. A ring of the clock at `v` clears the
infection at `v`; a ring of the clock on `(u, v)` transmits the infection from `u` to `v` when `u`
is infected and `v` is healthy. A vertex `y` is infected at time `t` exactly when an *infection
path* runs from an initially infected vertex at time `0` to `y` at time `t`: it moves forward in
time, stays at a vertex only while that vertex's clock does not ring, and crosses an oriented
edge `(u, v)` from `u` to `v` at a ring of that edge's clock.

## Main definitions

* `ProbabilityTheory.ContactProcess.clockLaw G`: the law of the clocks. Every clock is given by
  its sequence of interarrival times, and all interarrival times are independent with the
  standard exponential law.
* `recoveryTimes G ω v`: the rings of the rate-one clock at `v`.
* `transmissionTimes G λ ω e`: the rings of the rate-`λ` clock on the oriented edge `e`, the
  arrival times of its standard exponential interarrival times divided by `λ`.
* `InfectionPath G λ ω x s y t`: an infection path runs from `x` at time `s` to `y` at time `t`.
* `infected G λ ω A t`: the set `ξ(t)` of infected vertices at time `t` from `ξ(0) = A`.
* `survivalProb`, `rootRecurrenceProb`, `rootInfectedProb`: the probabilities, from `ξ(0) = {ρ}`,
  that `ξ(t) ≠ ∅` for all `t`, that `ρ ∈ ξ(t)` for arbitrarily large `t`, and that `ρ ∈ ξ(t)`.
* `lambda1`, `lambdaA`, `lambdaB`, `lambda2`: the survival thresholds of Pemantle's
  Definitions 1.1.

## Main results

* `iIndepFun_clocks`, `isPoissonProcess_recovery`, `isPoissonProcess_transmission`: under
  `clockLaw G` the clocks are independent, the clock at each vertex is a Poisson process of
  rate `1`, and for `λ > 0` the clock on each oriented edge is a Poisson process of rate `λ`.
* `infected_mono`: the process is attractive. With the same clocks, inclusion of the initial
  infected sets is preserved at all times.

## Implementation notes

* All infection rates share the one law `clockLaw G`: the clock on an oriented edge at rate `λ`
  divides the standard exponential interarrival times of that edge by `λ`.
* An infection path may not stay at a vertex across a ring of that vertex's clock in the
  half-open interval from its arrival at the vertex to its departure. The choice of open or closed
  ends matters only when two clocks ring at the same time or a clock rings at time `0`.
* The clocks and infection paths are defined on any graph `G`; the homogeneous tree enters only
  through the hypotheses of the statements about it.
* The probabilities are the values of `clockLaw G` on sets of samples; Lean evaluates a measure on
  any set as its outer measure, and this file does not prove these sets measurable.
* A threshold is an infimum in `ℝ≥0∞` over positive rates, so it is `∞` when no positive rate has
  the property.

## References

* R. Pemantle, *The contact process on trees*, Ann. Probab. 20 (1992), 2089–2116, §1 and §2.
* R. Durrett, *Lecture Notes on Particle Systems and Percolation*, Wadsworth (1988).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory.ContactProcess

variable {V : Type*} (G : SimpleGraph V)

/-- The clocks of the graphical representation of the contact process on `G`: one at each vertex
`v` (`Sum.inl v`), and one on each oriented edge, an ordered pair `(u, v)` of adjacent vertices
(`Sum.inr`). -/
abbrev Clock : Type _ := V ⊕ {p : V × V // G.Adj p.1 p.2}

/-- A sample of the graphical representation: the sequence of interarrival times of each clock.
-/
abbrev Sample : Type _ := Clock G → ℕ → ℝ

/-- The law of the graphical representation: all interarrival times are independent with the
standard exponential law, of rate one. -/
noncomputable def clockLaw : Measure (Sample G) :=
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)

/-- The rings of the rate-one clock at the vertex `v`: the arrival times `S₁, S₂, …` of the
interarrival times `ω (Sum.inl v)`, where `Sₖ` is the sum of the first `k` of them. -/
noncomputable def recoveryTimes (ω : Sample G) (v : V) : Set ℝ :=
  Set.range fun k : ℕ =>
    PoissonProcess.arrivalTime (fun i (ω' : Sample G) => ω' (Sum.inl v) i) (k + 1) ω

/-- The rings of the rate-`lam` clock on the oriented edge `e`: the arrival times of the
interarrival times `ω (Sum.inr e) i / lam`. For `lam = 0` every arrival time is `0`, since
division by zero gives zero; the thresholds below use only positive rates. -/
noncomputable def transmissionTimes (lam : ℝ≥0) (ω : Sample G)
    (e : {p : V × V // G.Adj p.1 p.2}) : Set ℝ :=
  Set.range fun k : ℕ =>
    PoissonProcess.arrivalTime (fun i (ω' : Sample G) => ω' (Sum.inr e) i / lam) (k + 1) ω

/-- `InfectionPath G lam ω x s y t`: in the graphical representation `ω` with infection rate
`lam`, an infection path runs from the vertex `x` at time `s` to the vertex `y` at time `t`. -/
inductive InfectionPath (lam : ℝ≥0) (ω : Sample G) : V → ℝ → V → ℝ → Prop
  /-- Stay at `x` from time `s` to a time `t ≥ s` when no ring of the clock at `x` lies in
  `(s, t]`. -/
  | stay {x : V} {s t : ℝ} : s ≤ t → (∀ r ∈ recoveryTimes G ω x, r ≤ s ∨ t < r) →
      InfectionPath lam ω x s x t
  /-- Follow a path to `u` at time `r`, cross the oriented edge `(u, v)` at a ring `r` of its
  clock, and follow a path from `v` at time `r`. -/
  | cross {x u v y : V} {s r t : ℝ} (huv : G.Adj u v) : InfectionPath lam ω x s u r →
      r ∈ transmissionTimes G lam ω ⟨(u, v), huv⟩ → InfectionPath lam ω v r y t →
      InfectionPath lam ω x s y t

/-- The set `ξ(t)` of vertices infected at time `t` when the set of vertices infected at time `0`
is `A`: the vertices `y` such that an infection path runs from a vertex of `A` at time `0` to `y`
at time `t`. -/
def infected (lam : ℝ≥0) (ω : Sample G) (A : Set V) (t : ℝ≥0) : Set V :=
  {y | ∃ x ∈ A, InfectionPath G lam ω x 0 y t}

/-- The survival probability `P^ρ_λ(ξ(t) ≠ ∅ for all t ≥ 0)` of the contact process with
infection rate `lam` started from `ξ(0) = {ρ}`. -/
noncomputable def survivalProb (lam : ℝ≥0) (ρ : V) : ℝ≥0∞ :=
  clockLaw G {ω | ∀ t : ℝ≥0, (infected G lam ω {ρ} t).Nonempty}

/-- The probability `P^ρ_λ(ρ ∈ ξ(t) for arbitrarily large t)` for the contact process with
infection rate `lam` started from `ξ(0) = {ρ}`. -/
noncomputable def rootRecurrenceProb (lam : ℝ≥0) (ρ : V) : ℝ≥0∞ :=
  clockLaw G {ω | ∀ T : ℝ≥0, ∃ t ≥ T, ρ ∈ infected G lam ω {ρ} t}

/-- The probability `p_λ(t) = P^ρ_λ(ρ ∈ ξ(t))` for the contact process with infection rate `lam`
started from `ξ(0) = {ρ}`. -/
noncomputable def rootInfectedProb (lam : ℝ≥0) (ρ : V) (t : ℝ≥0) : ℝ≥0∞ :=
  clockLaw G {ω | ρ ∈ infected G lam ω {ρ} t}

/-- The threshold `λ₁ = inf {λ > 0 : P^ρ_λ(ξ(t) ≠ ∅ for all t ≥ 0) > 0}`, with `inf ∅ = ∞`. -/
noncomputable def lambda1 (ρ : V) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam) (_ : 0 < survivalProb G lam ρ), (lam : ℝ≥0∞)

/-- The threshold `λ_a = inf {λ > 0 : P^ρ_λ(ρ ∈ ξ(t) for arbitrarily large t) > 0}`, with
`inf ∅ = ∞`. -/
noncomputable def lambdaA (ρ : V) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam) (_ : 0 < rootRecurrenceProb G lam ρ), (lam : ℝ≥0∞)

/-- The threshold `λ_b = inf {λ > 0 : limsup_{t → ∞} p_λ(t) > 0}`, with `inf ∅ = ∞`. -/
noncomputable def lambdaB (ρ : V) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam) (_ : 0 < limsup (rootInfectedProb G lam ρ) atTop),
    (lam : ℝ≥0∞)

/-- The threshold `λ₂ = inf {λ > 0 : liminf_{t → ∞} p_λ(t) > 0}`, with `inf ∅ = ∞`. -/
noncomputable def lambda2 (ρ : V) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam) (_ : 0 < liminf (rootInfectedProb G lam ρ) atTop),
    (lam : ℝ≥0∞)

section Clocks

/-- Dividing a standard exponential variable by `r > 0` gives the exponential law of rate `r`. -/
private theorem map_div_expMeasure_one {r : ℝ} (hr : 0 < r) :
    (expMeasure 1).map (fun x : ℝ => x / r) = expMeasure r := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure hr
  have hmeas : Measurable fun x : ℝ => x / r := measurable_id.div_const r
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun x : ℝ => x / r) ⁻¹' Set.Iic a = Set.Iic (r * a) := by
    ext x
    simp [div_le_iff₀ hr, mul_comm]
  rw [hpre, ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hr]
  simp only [one_mul, mul_nonneg_iff_of_pos_left hr]

private theorem map_eval_clockLaw (c : Clock G) :
    (clockLaw G).map (fun ω : Sample G => ω c) =
      Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact Measure.infinitePi_map_eval _ c

private theorem measurable_interarrival (c : Clock G) (i : ℕ) :
    Measurable fun ω : Sample G => ω c i :=
  (measurable_pi_apply i).comp (measurable_pi_apply c)

private theorem hasLaw_interarrival (c : Clock G) (i : ℕ) :
    HasLaw (fun ω : Sample G => ω c i) (expMeasure 1) (clockLaw G) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨(measurable_interarrival G c i).aemeasurable, ?_⟩
  have h : (fun ω : Sample G => ω c i) = (fun f : ℕ → ℝ => f i) ∘ fun ω : Sample G => ω c := rfl
  rw [h, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply c), map_eval_clockLaw,
    Measure.infinitePi_map_eval]

private theorem iIndepFun_interarrival (c : Clock G) :
    iIndepFun (fun i (ω : Sample G) => ω c i) (clockLaw G) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (clockLaw G) := by unfold clockLaw; infer_instance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => measurable_interarrival G c i]
  simp_rw [(hasLaw_interarrival G c _).map_eq]
  exact map_eval_clockLaw G c

/-- **The clocks are independent.** Under `clockLaw G`, the interarrival sequences of the
different clocks are independent. -/
theorem iIndepFun_clocks : iIndepFun (fun (c : Clock G) (ω : Sample G) => ω c) (clockLaw G) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (clockLaw G) := by unfold clockLaw; infer_instance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun c => measurable_pi_apply c]
  simp_rw [map_eval_clockLaw]
  simp only [Measure.map_id']
  rfl

/-- **The clock at a vertex is a rate-one Poisson process.** Under `clockLaw G`, the number of
rings of the clock at `v` in `[0, t]`, the counting process of its interarrival times, is a
Poisson process of rate `1`. -/
theorem isPoissonProcess_recovery (v : V) :
    IsPoissonProcess (PoissonProcess.count fun i (ω : Sample G) => ω (Sum.inl v) i) 1
      (clockLaw G) :=
  PoissonProcess.isPoissonProcess_count one_pos (fun i => by
      simpa using hasLaw_interarrival G (Sum.inl v) i)
    (iIndepFun_interarrival G (Sum.inl v))

/-- **The clock on an oriented edge is a rate-`λ` Poisson process.** For `lam > 0`, under
`clockLaw G`, the number of rings of the clock on the oriented edge `e` in `[0, t]`, the counting
process of its interarrival times, is a Poisson process of rate `lam`. -/
theorem isPoissonProcess_transmission {lam : ℝ≥0} (hlam : 0 < lam)
    (e : {p : V × V // G.Adj p.1 p.2}) :
    IsPoissonProcess (PoissonProcess.count fun i (ω : Sample G) => ω (Sum.inr e) i / lam) lam
      (clockLaw G) := by
  refine PoissonProcess.isPoissonProcess_count hlam
    (fun i => ⟨((measurable_interarrival G _ i).div_const _).aemeasurable, ?_⟩) ?_
  · have h : (fun ω : Sample G => ω (Sum.inr e) i / lam) =
        (fun x : ℝ => x / lam) ∘ fun ω : Sample G => ω (Sum.inr e) i := rfl
    rw [h, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x / (lam : ℝ))
      (measurable_interarrival G _ i),
      (hasLaw_interarrival G (Sum.inr e) i).map_eq, map_div_expMeasure_one (by exact_mod_cast hlam)]
  · exact (iIndepFun_interarrival G (Sum.inr e)).comp (fun _ x => x / lam)
      fun _ => by fun_prop

end Clocks

/-- **The contact process is attractive.** With the same clocks, inclusion of the initial
infected sets is preserved at all times: if `A ⊆ B`, then `ξ(t)` from `A` is contained in `ξ(t)`
from `B` for every `t`. -/
theorem infected_mono (lam : ℝ≥0) (ω : Sample G) {A B : Set V} (hAB : A ⊆ B) (t : ℝ≥0) :
    infected G lam ω A t ⊆ infected G lam ω B t :=
  fun _ ⟨x, hx, h⟩ => ⟨x, hAB hx, h⟩

end ProbabilityTheory.ContactProcess
