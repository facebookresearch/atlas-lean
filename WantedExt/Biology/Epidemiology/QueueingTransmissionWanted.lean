/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
# The queueing-theoretic reproduction number of a service facility

Kang, Doroudi, Delasay and Wickeham study transmission in a service facility
whose customers arrive in a Poisson process and are served by an ergodic
queueing system in steady state. One arriving customer is infectious (the IC)
and the others are susceptible; infection status influences neither arrivals
nor services nor scheduling. By PASTA the IC finds the system in state `s`
with probability `π s`, with `n s` other customers present, and its
*sojourn-time overlap* with customer `i` present at its arrival is
`Wᵢ⁽ˢ⁾ = min (dᵢ, d) - a`, where `a` and `d` are the IC's arrival and
departure times. A customer is infected exactly when its overlap reaches its
*transmission threshold*, and the thresholds are i.i.d. and independent of
everything else.

Proposition 1 computes the expected number of customers the IC infects as
`2 ∑ s, π s ∑ i, P(Wᵢ⁽ˢ⁾ ≥ θ)`: the customers present at the IC's arrival
contribute the inner sum, and in steady state those arriving during its
sojourn contribute as much again, which is the factor `2`. Corollary 1
rewrites it through Laplace transforms when the thresholds are exponential,
and Propositions 2 and 3 evaluate it in M/M/1/FCFS and M/M/c/FCFS.

`ServiceFacility` is the model: the arrival and departure times of the other
customers, the IC arriving at time `0` and leaving at `sojourn`, i.i.d.
thresholds independent of those times, and shift invariance of the law of the
times, which is the steady state the page assumes. `expected_infectedCount_eq`
is Proposition 1 over that model, with the IC's own infections on the left and
twice the contribution of the customers present at its arrival on the right;
the factor `2` is content, not hypothesis.

The page's displayed formula is `facilityR0`, over the state law `π`, the
occupancies `n` and the infection probabilities `p`; Corollary 1 and the two
closed forms are stated in that form, with `mm1OverlapLaplace`,
`mmcOverlapLaplace`, `mmcStationary` and `erlangC` the quantities the source
gives.

Sources: Kang Kang, Sherwin Doroudi, Mohammad Delasay and Alexander Wickeham,
"A queueing-theoretic framework for evaluating transmission risks in service
facilities during a pandemic", Production and Operations Management 31(7)
(2022), https://doi.org/10.1111/poms.13675; read in arXiv:2103.13441v1, whose
numbering the page uses: Section 3 (model), Section 4 (Proposition 1,
Corollary 1, Propositions 2 and 3, with Appendix A for the factor `2` and
Appendix B for the M/M/c transforms),
https://doi.org/10.48550/arXiv.2103.13441.
-/

namespace WantedExt.Biology.Epidemiology.QueueingTransmissionWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A service facility in steady state with one infectious customer, as on the
page: `arrival k` and `departure k` are the times of customer `k`, the
infectious customer arrives at time `0` and leaves at `sojourn`, and
`threshold k` is customer `k`'s transmission threshold. The thresholds are
i.i.d. with law `thresholdLaw` and independent of the arrival and departure
times, which is the page's assumption that infection status does not
influence the queue, and `shiftInvariant` is its steady state. -/
structure ServiceFacility (P : Measure Ω) where
  /-- Arrival time of customer `k`; negative for a customer already present
  when the infectious customer arrives. -/
  arrival : ℕ → Ω → ℝ
  /-- Departure time of customer `k`. -/
  departure : ℕ → Ω → ℝ
  /-- Departure time of the infectious customer, which arrives at time `0`. -/
  sojourn : Ω → ℝ
  /-- Transmission threshold of customer `k`. -/
  threshold : ℕ → Ω → ℝ
  /-- A customer leaves after it arrives. -/
  arrival_le_departure : ∀ k ω, arrival k ω ≤ departure k ω
  /-- The infectious customer stays a nonnegative time. -/
  sojourn_nonneg : ∀ ω, 0 ≤ sojourn ω
  /-- Only finitely many customers are in the system while it stays. -/
  finite_overlap : ∀ ω,
    {k | arrival k ω < sojourn ω ∧ 0 < departure k ω}.Finite
  /-- The law of a transmission threshold. -/
  thresholdLaw : Measure ℝ
  /-- The thresholds are identically distributed. -/
  threshold_law : ∀ k, P.map (threshold k) = thresholdLaw
  /-- The thresholds are independent. -/
  threshold_iIndep : iIndepFun threshold P
  /-- The thresholds are independent of the times of the queue. -/
  threshold_indep : ∀ k,
    IndepFun (threshold k)
      (fun ω => (fun j => arrival j ω, fun j => departure j ω, sojourn ω)) P
  /-- Steady state: a time shift leaves the law of the times unchanged. -/
  shiftInvariant : ∀ t : ℝ,
    P.map (fun ω => (fun k => arrival k ω - t, fun k => departure k ω - t)) =
      P.map (fun ω => (fun k => arrival k ω, fun k => departure k ω))

namespace ServiceFacility

variable {P : Measure Ω} (F : ServiceFacility P)

/-- The sojourn-time overlap of the infectious customer with customer `k`:
the length of the time both are in the system. -/
noncomputable def overlap (k : ℕ) (ω : Ω) : ℝ :=
  max 0 (min (F.departure k ω) (F.sojourn ω) - max (F.arrival k ω) 0)

/-- The customers present when the infectious customer arrives. -/
noncomputable def presentSet (ω : Ω) : Set ℕ :=
  {k | F.arrival k ω < 0 ∧ 0 < F.departure k ω}

/-- The customers the infectious customer infects: those whose overlap with it
is positive and reaches their threshold. -/
noncomputable def infectedSet (ω : Ω) : Set ℕ :=
  {k | 0 < F.overlap k ω ∧ F.threshold k ω ≤ F.overlap k ω}

/-- The number of customers the infectious customer infects. -/
noncomputable def infectedCount (ω : Ω) : ℝ≥0∞ :=
  (F.infectedSet ω).encard

/-- The expected number of infections among the customers present at the
infectious customer's arrival, written through the threshold law: each such
customer is infected with probability `P(θ ≤ Wᵢ)`. -/
noncomputable def presentInfectionMass (ω : Ω) : ℝ≥0∞ :=
  ∑' k : F.presentSet ω, F.thresholdLaw (Set.Iic (F.overlap k ω))

end ServiceFacility

/-- The page's displayed reproduction number
`R₀ = 2 ∑ s, π s ∑ i, p s i`, over the state law `π` seen by the infectious
customer, the number `n s` of other customers present in state `s` and the
infection probabilities `p s i = P(Wᵢ⁽ˢ⁾ ≥ θ)`. -/
noncomputable def facilityR0 {S : Type*} (π : S → ℝ) (n : S → ℕ)
    (p : (s : S) → Fin (n s) → ℝ) : ℝ :=
  2 * ∑' s : S, π s * ∑ i : Fin (n s), p s i

/-- **The reproduction number of a service facility** (Kang, Doroudi, Delasay
and Wickeham, Proposition 1). In steady state the expected number of customers
infected by one infectious customer is twice the expected number of infections
among the customers present at its arrival — the page's
`2 ∑ s, π s ∑ i, P(Wᵢ⁽ˢ⁾ ≥ θ)`, conditioning on the state the infectious
customer sees — for any threshold distribution.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Proposition 1 with Appendix A
(Section 4 of arXiv:2103.13441v1). -/
theorem_wanted expected_infectedCount_eq {P : Measure Ω}
    [IsProbabilityMeasure P] (F : ServiceFacility P) :
    ∫⁻ ω, F.infectedCount ω ∂P = 2 * ∫⁻ ω, F.presentInfectionMass ω ∂P

/-- **Exponential thresholds, pointwise** (Kang, Doroudi, Delasay and
Wickeham, Corollary 1). For an exponential threshold of rate `α` independent
of a nonnegative overlap `W`, the infection probability is `1 - E[e^(-α W)]`,
one minus the Laplace transform of the overlap at `α`.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Corollary 1 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted prob_le_overlap_of_exponential {P : Measure Ω}
    [IsProbabilityMeasure P] (α : ℝ) (hα : 0 < α) (W θ : Ω → ℝ)
    (hW : ∀ ω, 0 ≤ W ω) (hθ : P.map θ = expMeasure α)
    (hindep : IndepFun W θ P) :
    P.real {ω | θ ω ≤ W ω} = 1 - ∫ ω, Real.exp (-(α * W ω)) ∂P

/-- **Exponential thresholds, in the reproduction number** (Kang, Doroudi,
Delasay and Wickeham, Corollary 1). With exponential thresholds the
reproduction number is `2 (E[N] - ∑ s, π s ∑ i, W̃ᵢ⁽ˢ⁾(α))`, where `E[N]` is
the time-average number of customers in the system and `W̃` the Laplace
transform of the overlap.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Corollary 1 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted facilityR0_of_exponential {S : Type*} (π : S → ℝ) (n : S → ℕ)
    (laplace : (s : S) → Fin (n s) → ℝ)
    (hN : Summable fun s : S => π s * (n s : ℝ))
    (hL : Summable fun s : S => π s * ∑ i : Fin (n s), laplace s i) :
    facilityR0 π n (fun s i => 1 - laplace s i) =
      2 * ((∑' s : S, π s * n s) -
        ∑' s : S, π s * ∑ i : Fin (n s), laplace s i)

/-- The Laplace transform `1 / (1 + η)^i` at `α` of the `Erlang(i, μ)` overlap
of M/M/1/FCFS, with `η = α / μ` the normalized transmission rate. -/
noncomputable def mm1OverlapLaplace (η : ℝ) (i : ℕ) : ℝ := ((1 + η) ^ i)⁻¹

/-- The reproduction number of M/M/1/FCFS in closed form,
`2 (ρ / (1 - ρ)) (η / (η + 1 - ρ))`. -/
noncomputable def mm1R0 (ρ η : ℝ) : ℝ := 2 * (ρ / (1 - ρ)) * (η / (η + 1 - ρ))

/-- **M/M/1/FCFS** (Kang, Doroudi, Delasay and Wickeham, Proposition 2). With
load `ρ = λ / μ < 1`, exponential thresholds of rate `α`, normalized
transmission rate `η = α / μ`, geometric stationary law `π s = (1 - ρ) ρ^s`
and `Erlang(i, μ)` overlaps with Laplace transforms `1 / (1 + η)^i`, the
reproduction number is `2 (ρ / (1 - ρ)) (η / (η + 1 - ρ))`.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Proposition 2 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted facilityR0_mm1 (ρ η : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    facilityR0 (fun s : ℕ => (1 - ρ) * ρ ^ s) (fun s => s)
        (fun _ i => 1 - mm1OverlapLaplace η (i + 1)) = mm1R0 ρ η

/-- **Shape of the M/M/1 reproduction number** (Kang, Doroudi, Delasay and
Wickeham, Proposition 2). In the arrival rate it is convex and increasing, in
the service rate convex and decreasing, and in the transmission rate concave
and increasing; the infection rate `λ R₀` is convex and increasing in the
arrival rate as well.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Proposition 2 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted mm1R0_shape (μ α lam : ℝ) (hμ : 0 < μ) (hα : 0 < α)
    (hlam : 0 < lam) (hlam' : lam < μ) :
    (MonotoneOn (fun l => mm1R0 (l / μ) (α / μ)) (Set.Ioo 0 μ) ∧
        ConvexOn ℝ (Set.Ioo 0 μ) fun l => mm1R0 (l / μ) (α / μ)) ∧
      (MonotoneOn (fun l => l * mm1R0 (l / μ) (α / μ)) (Set.Ioo 0 μ) ∧
        ConvexOn ℝ (Set.Ioo 0 μ) fun l => l * mm1R0 (l / μ) (α / μ)) ∧
      (AntitoneOn (fun m => mm1R0 (lam / m) (α / m)) (Set.Ioi lam) ∧
        ConvexOn ℝ (Set.Ioi lam) fun m => mm1R0 (lam / m) (α / m)) ∧
      (MonotoneOn (fun a => mm1R0 (lam / μ) (a / μ)) (Set.Ioi 0) ∧
        ConcaveOn ℝ (Set.Ioi 0) fun a => mm1R0 (lam / μ) (a / μ))

/-- The Erlang-C probability `C(c, ρ)` of M/M/c with `c` servers and load `ρ`:
`((cρ)^c / ((1-ρ) c!)) / (∑_{s<c} (cρ)^s / s! + (cρ)^c / ((1-ρ) c!))`. -/
noncomputable def erlangC (c : ℕ) (ρ : ℝ) : ℝ :=
  ((c * ρ) ^ c / ((1 - ρ) * (Nat.factorial c : ℝ))) /
    ((∑ s ∈ Finset.range c, (c * ρ) ^ s / (Nat.factorial s : ℝ)) +
      (c * ρ) ^ c / ((1 - ρ) * (Nat.factorial c : ℝ)))

/-- The stationary law of the number in system of M/M/c with load `ρ`, as the
source gives it: `C(c, ρ) c! (1 - ρ) / (s! (cρ)^(c-s))` for `s ≤ c` and
`C(c, ρ) (1 - ρ) ρ^(s-c)` for `s > c`. -/
noncomputable def mmcStationary (c : ℕ) (ρ : ℝ) (s : ℕ) : ℝ :=
  if s ≤ c then erlangC c ρ * ((Nat.factorial c : ℝ) * (1 - ρ)) /
      ((Nat.factorial s : ℝ) * (c * ρ) ^ (c - s))
  else erlangC c ρ * (1 - ρ) * ρ ^ (s - c)

/-- The Laplace transform of the overlap of the infectious customer with the
`i`-th of the `s` customers present, in M/M/c/FCFS with normalized
transmission rate `η`, as the source computes it: `2 / (η + 2)` while the
system is below capacity, and two further branches once it is at or above it.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Proposition 3 with Appendix B
(Section 4 of arXiv:2103.13441v1). -/
noncomputable def mmcOverlapLaplace (c : ℕ) (η : ℝ) (s i : ℕ) : ℝ :=
  if s < c then 2 / (η + 2)
  else if i ≤ c then
    (η * ((c - 1 : ℝ) / (η + c)) ^ (s - c + 1) + η + 2) / (η ^ 2 + 3 * η + 2)
  else
    ((c / (η + c) : ℝ) ^ (i - c) *
        (η * ((c - 1 : ℝ) / (η + c)) ^ (s - i + 1) + η + 2)) /
      (η ^ 2 + 3 * η + 2)

/-- **M/M/c/FCFS** (Kang, Doroudi, Delasay and Wickeham, Proposition 3). With
`c` servers, load `ρ = λ / (c μ) < 1`, exponential thresholds and normalized
transmission rate `η = α / μ`, the reproduction number is
`2 (ρ/(1-ρ) C(c,ρ) + cρ - (1/(η+2)) (C(c,ρ) (2cρ - cη)/(η + c - cρ) + 2cρ))`.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 31(7) (2022), Proposition 3 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted facilityR0_mmc (c : ℕ) (hc : 0 < c) (ρ η : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hη : 0 < η) :
    facilityR0 (mmcStationary c ρ) (fun s => s)
        (fun s i => 1 - mmcOverlapLaplace c η s (i + 1)) =
      2 * ((ρ / (1 - ρ)) * erlangC c ρ + c * ρ -
        (1 / (η + 2)) *
          (erlangC c ρ * ((2 * c * ρ - c * η) / (η + c - c * ρ)) + 2 * c * ρ))

end WantedExt.Biology.Epidemiology.QueueingTransmissionWanted
