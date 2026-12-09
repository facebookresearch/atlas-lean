/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Data.List.Sort

/-! # Thompson sampling for metapopulation vaccine allocation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted

/-- The model's parameters for `n` regions: populations `P_i`, mobility neighbors `N_i`, flows
`f_ij`, transmission rates `β_i`, removal rates `γ_i`, mortality fractions `λ_i` and vaccination
costs `C_i`. -/
structure Parameters (n : ℕ) where
  /-- Population, measured in people. -/
  population : Fin n → ℝ
  /-- Mobility neighbors. -/
  neighbors : Fin n → Finset (Fin n)
  /-- People moving from the first region to the second per period. -/
  flow : Fin n → Fin n → ℝ
  /-- Transmission rate per period. -/
  beta : Fin n → ℝ
  /-- Removal rate per period. -/
  gamma : Fin n → ℝ
  /-- Fraction of removals that die. -/
  mortality : Fin n → ℝ
  /-- Cost of allocating vaccination fraction one. -/
  cost : Fin n → ℝ

/-- The outflow-normalized mobility rate `p_ij = f_ij / ∑_r f_ir` from region `i` to region `j`,
with `x / 0 = 0` when region `i` has no outflow. -/
noncomputable def flowRate {n : ℕ} (q : Parameters n) (i j : Fin n) : ℝ :=
  q.flow i j / ∑ r, q.flow i r

/-- Total mobility divided by total population. -/
noncomputable def mobilityRatio {n : ℕ} (q : Parameters n) : ℝ :=
  (∑ i, ∑ j, q.flow i j) / ∑ i, q.population i

/-- Admissible parameters, with population `P_i`, cost `C_i`, flows `f_ij`, neighbours `N_i`, rates
`β_i`, `γ_i` and mortality `λ_i`: `0 < n`; for every region `i`, `0 < P_i`, `0 < C_i`, positive
outflow `0 < ∑_j f_ij` and inflow `0 < ∑_j f_ji` (the inflow makes the turnover time finite),
`0 ≤ β_i`, `0 ≤ γ_i` and `λ_i ∈ [0, 1]`; every flow `f_ij ≥ 0`, with `f_ij = 0` for `j ∉ N_i`;
balanced flows `p_ij P_i = p_ji P_j`, where `p` is `flowRate`; and proportional outflow
`∑_j f_ij = ρ P_i`, where `ρ` is `mobilityRatio`. -/
def Admissible {n : ℕ} (q : Parameters n) : Prop :=
  0 < n ∧
  (∀ i, 0 < q.population i ∧ 0 < q.cost i ∧ 0 < ∑ j, q.flow i j ∧
    0 < ∑ j, q.flow j i ∧ 0 ≤ q.beta i ∧ 0 ≤ q.gamma i ∧
    q.mortality i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i j, 0 ≤ q.flow i j ∧ (j ∉ q.neighbors i → q.flow i j = 0)) ∧
  (∀ i j, flowRate q i j * q.population i = flowRate q j i * q.population j) ∧
  (∀ i, ∑ j, q.flow i j = mobilityRatio q * q.population i)

/-- Susceptible, infected, and recovered fractions; deaths are the residual fraction. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- The residual death fraction `D_i = 1 - S_i - I_i - R_i`. -/
def deaths {n : ℕ} (z : State n) (i : Fin n) : ℝ :=
  1 - z.1 i - z.2.1 i - z.2.2 i

/-- A physical compartment state: in every region, `S_i ≥ 0`, `I_i ≥ 0`, `R_i ≥ 0` and the residual
death fraction `1 - S_i - I_i - R_i ≥ 0`. -/
def ValidState {n : ℕ} (z : State n) : Prop :=
  ∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2.1 i ∧ 0 ≤ z.2.2 i ∧ 0 ≤ deaths z i

/-- Mobility exchange of a compartment fraction `u` at region `i`: `ρ ∑_{j ∈ N_i} p_ij (u_j - u_i)`,
where `ρ` is `mobilityRatio`, `p` is `flowRate` and `N_i` the neighbours of `i`. -/
noncomputable def exchange {n : ℕ} (q : Parameters n) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j * (u j - u i)

/-- One discrete-time SIRD step with mobility exchange `E` (`exchange`):
`S_i' = S_i - β_i S_i I_i + E_i(S)`, `I_i' = I_i + β_i S_i I_i - γ_i I_i + E_i(I)` and
`R_i' = R_i + (1 - λ_i) γ_i I_i + E_i(R)`, where `λ_i` is the mortality of region `i`. -/
noncomputable def sirdStep {n : ℕ} (q : Parameters n) (z : State n) : State n :=
  (fun i => z.1 i - q.beta i * z.1 i * z.2.1 i + exchange q z.1 i,
   fun i => z.2.1 i + q.beta i * z.1 i * z.2.1 i - q.gamma i * z.2.1 i +
     exchange q z.2.1 i,
   fun i => z.2.2 i + (1 - q.mortality i) * q.gamma i * z.2.1 i +
     exchange q z.2.2 i)

/-- If for every region `i` the functions `S_i`, `I_i`, `R_i` solve the SIR system for `t ≥ 0` with
rates `β_i`, `γ_i` and total population one (`SIR.IsSolution`), then the SIRD step of their values
at `t = 0` is `S_i(0) + S_i'(0) + E_i(S(0))`, `I_i(0) + I_i'(0) + E_i(I(0))` and
`R_i(0) + (1 - λ_i) R_i'(0) + E_i(R(0))`, where `E` is the mobility exchange and `λ_i` the
mortality: an Euler step of the SIR system with a survival factor on recovered removals. It
identifies derivatives, not the solution's values one period later. -/
theorem sirdStep_eq_sirEuler {n : ℕ} (q : Parameters n)
    (S I R : Fin n → ℝ → ℝ)
    (h : ∀ i, MathlibExt.Biology.Epidemiology.SIR.IsSolution
      (q.beta i) (q.gamma i) 1 (S i) (I i) (R i)) :
    sirdStep q (fun i => S i 0, fun i => I i 0, fun i => R i 0) =
      (fun i => S i 0 + deriv (S i) 0 + exchange q (fun j => S j 0) i,
       fun i => I i 0 + deriv (I i) 0 + exchange q (fun j => I j 0) i,
       fun i => R i 0 + (1 - q.mortality i) * deriv (R i) 0 +
         exchange q (fun j => R j 0) i) := by
  ext i <;> simp only [sirdStep,
    (h i).hasDerivAt_susceptible 0 le_rfl |>.deriv,
    (h i).hasDerivAt_infected 0 le_rfl |>.deriv,
    (h i).hasDerivAt_removed 0 le_rfl |>.deriv, div_one] <;> ring

/-- Susceptible fractions after vaccination with efficiencies `η` and allocation `x`:
`S_i (1 - η_i x_i)` for `i ∈ V` and `S_i` otherwise. -/
noncomputable def vaccinated {n : ℕ} (V : Finset (Fin n)) (S η x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i ∈ V then S i * (1 - η i * x i) else S i

/-- The sum over controlled regions of the susceptible fraction after vaccination and one SIRD step:
`∑_{i ∈ V} S_i'`, where `S'` is the susceptible part of `sirdStep` applied to
`(vaccinated V S η x, I, R)`. It is the integrand of the allocation objective of Rey, Hammad and
Saberi (arXiv:2109.10004, Eq. (7)), with the random efficiencies replaced by `η`. -/
noncomputable def susceptibleCount {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, (sirdStep q (vaccinated V z.1 η x, z.2.1, z.2.2)).1 i

/-- The coefficient of a controlled region `j`'s allocation `x_j` in `susceptibleCount`:
`l_j = -η_j S_j (1 - β_j I_j - ρ ∑_{r ∈ N_j} p_jr + ρ ∑_{i ∈ V, j ∈ N_i} p_ij)`, where `ρ` is
`mobilityRatio` and `p` is `flowRate`. The last sum collects region `j`'s exchange contributions
to every controlled region. -/
noncomputable def loss {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η : Fin n → ℝ) (j : Fin n) : ℝ :=
  -(η j * z.1 j) *
    (1 - q.beta j * z.2.1 j -
      mobilityRatio q * (∑ r ∈ q.neighbors j, flowRate q j r) +
     mobilityRatio q * ∑ i ∈ V,
       if j ∈ q.neighbors i then flowRate q i j else 0)

/-- Feasible allocations: `0 ≤ x_i ≤ cap_i` for `i ∈ V`, `x_i = 0` for `i ∉ V`, and
`∑_{i ∈ V} C_i x_i ≤ budget`, where `C_i` is the cost of region `i`. -/
def Feasible {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, i ∈ V → x i ∈ Set.Icc 0 (cap i)) ∧
  (∀ i, i ∉ V → x i = 0) ∧ (∑ i ∈ V, q.cost i * x i) ≤ budget

/-- The linear objective `∑_{i ∈ V} l_i x_i`. -/
noncomputable def objective {n : ℕ} (V : Finset (Fin n)) (l x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, l i * x i

/-- Controlled nodes in increasing loss-to-cost order. -/
noncomputable def ratioOrder {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (l : Fin n → ℝ) : List (Fin n) :=
  V.toList.mergeSort (fun i j => decide (l i / q.cost i ≤ l j / q.cost j))

/-- Greedy filling of a list of regions with budget `B`, losses `l`, caps `cap` and costs `C_i` (the
cost of region `i`): the empty list allocates zero everywhere; for a list `i :: rest`, region `i`
gets `a = min(max(0, cap_i), max(0, B) / C_i)` if `l_i < 0` and `a = 0` otherwise, and the other
values are those of filling `rest` with the remaining budget `B - C_i a`. For positive costs `C_i`,
the clamps keep `a` nonnegative when a cap or the budget is negative; division uses `x / 0 = 0`. -/
noncomputable def fill {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ)
  | [], _ => fun _ => 0
  | i :: rest, budget =>
    let amount := if l i < 0 then min (max 0 (cap i)) (max 0 budget / q.cost i) else 0
    Function.update (fill q l cap rest (budget - q.cost i * amount)) i amount

/-- The greedy fractional-knapsack allocation for sampled efficiencies `η`: with losses
`l = loss q V z η` and `C_i` the cost of region `i`, `fill` goes through the controlled regions in
increasing order of `l_i / C_i` (`ratioOrder`) with the caps `cap` and the budget, so a region with
`l_i < 0` gets `min(max(0, cap_i), max(0, B) / C_i)` of the remaining budget `B`, every other region
gets zero, and regions outside `V` get zero. -/
noncomputable def allocation {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η cap : Fin n → ℝ) (budget : ℝ) : Fin n → ℝ :=
  fill q (loss q V z η) cap (ratioOrder q V (loss q V z η)) budget

/-- A round records sampled efficiencies, allocations, and observations:
zero means absent, one success, and two failure. -/
abbrev Round (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin 3)

/-- The complete history before decision period `t + 1`: its entries are the rounds `(η, x, y)` of
periods `1` to `t`, coordinate `j` being period `j + 1`. -/
abbrev History (n t : ℕ) := Fin t → Round n

/-- The turnover time of region `i`: `m_i = ⌈P_i / ∑_j f_ji⌉`, its population over its total inflow
rounded up to whole periods (with `x / 0 = 0`, and `⌈x⌉ = 0` for `x ≤ 0`). -/
noncomputable def turnover {n : ℕ} (q : Parameters n) (i : Fin n) : ℕ :=
  Nat.ceil (q.population i / ∑ j, q.flow j i)

/-- The vaccination cap of region `i` after `t` completed periods, used at decision `t + 1`:
one minus the region's allocations over periods `max(t - m_i + 1, 1)` through `t`, where `m_i` is
`turnover q i` and coordinate `j` of the history is period `j + 1`. At the empty history the cap
is one. -/
noncomputable def rollingCap {n t : ℕ} (q : Parameters n) (h : History n t)
    (i : Fin n) : ℝ :=
  1 - ∑ j ∈ Finset.univ.filter (fun j : Fin t => t ≤ j.val + turnover q i), (h j).2.1 i

/-- Valid histories: every recorded allocation is nonnegative and zero outside `V`, and the rolling
cap of every region at this history is nonnegative. -/
def ValidHistory {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (h : History n t) : Prop :=
  (∀ j i, 0 ≤ (h j).2.1 i ∧ (i ∉ V → (h j).2.1 i = 0)) ∧
  (∀ i, 0 ≤ rollingCap q h i)

/-- The Beta success parameter of region `i`: one plus the number of recorded successes (observation
`1`) at `i` in the history. -/
noncomputable def successes {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 1 then 1 else 0

/-- The Beta failure parameter of region `i`: one plus the number of recorded failures (observation
`2`) at `i` in the history. -/
noncomputable def failures {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 2 then 1 else 0

/-- Independent Beta draws conditional on this complete history: at region `i`,
Beta(`successes h i`, `failures h i`). -/
noncomputable def beliefLaw {n t : ℕ} (h : History n t) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => betaMeasure (successes h i) (failures h i))

/-- The law of the observations given efficiencies `θ` and allocation `x`, independent across
regions: a vaccinated region (`x_i > 0`) is observed as a success `1` with probability `θ_i` and
as a failure `2` otherwise; any other region has the value `0`, meaning no observation. -/
noncomputable def observationLaw {n : ℕ} (θ : Fin n → unitInterval)
    (x : Fin n → ℝ) : Measure (Fin n → Fin 3) :=
  Measure.pi (fun i => if 0 < x i then bernoulliMeasure (1) (2) (θ i)
    else Measure.dirac 0)

/-- The conditional law of the next round given the history `h`: draw efficiencies `η` from
`beliefLaw h`, allocate `x = allocation q V z η (rollingCap q h) budget`, the greedy allocation
with the rolling caps and the budget, then draw observations `y` from `observationLaw θ x`; the
round is `(η, x, y)`. -/
noncomputable def roundLaw {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : State n) (budget : ℝ)
    (h : History n t) : Measure (Round n) :=
  (beliefLaw h).bind (fun η =>
    let x := allocation q V z η (rollingCap q h) budget
    (observationLaw θ x).map (fun y => (η, x, y)))

/-- **Metapopulation SIRD Thompson-sampling allocation.** The expected unweighted sum of controlled
susceptible fractions is affine with coefficients `loss`, as in the source's displayed objective.
Its minimization is equivalent to fractional knapsack. At every period, the history-conditioned
policy is a Markov kernel with independent Beta draws, greedy sampled allocation, and
Bernoulli feedback. Greedy allocation minimizes the sampled objective and preserves the rolling
caps; success and failure parameters increase only for the corresponding observed outcomes.

The parameters are admissible: at least one region, positive populations and costs, positive total
outflow and inflow in every region, nonnegative transmission and removal rates, mortality fractions
in [0, 1], nonnegative flows vanishing outside each region's neighbours, balanced flows p_ij P_i =
p_ji P_j and proportional outflow ∑_j f_ij = ρ P_i. The efficiency law has values in [0, 1] almost
surely. The affine-objective and minimization clauses assume a valid compartment state, a
probability law of the efficiencies with integrable coordinates of means `θ`, and allocations `x`
and `y` feasible for the given caps and budget. The greedy-allocation, rolling-cap and
parameter-update clauses assume a valid history (nonnegative allocations, zero outside the
controlled regions, nonnegative rolling caps), a valid compartment state and a nonnegative budget.
The source's numerical study takes `q.cost = q.population`.
The zero-flow case needs a separate turnover convention. Compartment admissibility is an
explicit input condition, not a claim that arbitrary discrete rates preserve fractions.
Periods start at one. The displayed cap is interpreted after the period's action and used
for the next decision. Nonnegative loss items need not consume a budget constrained by `≤`.
For an efficiency law, coordinate integrability and means specify the expectation; independence
is needed only for the policy's conditional draws. State and budget dependence on history is
measurable. `sirdStep_eq_sirEuler` relates the step to the SIR system.

Sources: D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget
sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4,
https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization
and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783,
https://doi.org/10.1016/j.omega.2022.102783. -/
public theorem_wanted exists_thompsonSampling_allocation {n : ℕ} (q : Parameters n)
    (hq : Admissible q) (V : Finset (Fin n)) (θ : Fin n → unitInterval) :
    (∀ (z : State n), ValidState z →
      ∀ (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
      (∀ i, Integrable (fun η => η i) μ) →
      (∀ i, ∫ η, η i ∂μ = (θ i : ℝ)) →
      (∀ᵐ η ∂μ, ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ), Feasible q V cap budget x →
        (∫ η, susceptibleCount q V z η x ∂μ) =
          susceptibleCount q V z (fun i => (θ i : ℝ)) (fun _ => 0) +
            objective V (loss q V z (fun i => (θ i : ℝ))) x ∧
        ((∀ y, Feasible q V cap budget y →
            (∫ η, susceptibleCount q V z η x ∂μ) ≤
              ∫ η, susceptibleCount q V z η y ∂μ) ↔
          ∀ y, Feasible q V cap budget y →
            objective V (loss q V z (fun i => (θ i : ℝ))) x ≤
              objective V (loss q V z (fun i => (θ i : ℝ))) y)) ∧
    (∀ (t : ℕ) (z : History n t → State n) (budget : History n t → ℝ),
      Measurable z → Measurable budget →
      ∃ κ : Kernel (History n t) (Round n), IsMarkovKernel κ ∧
        (∀ h, κ h = roundLaw q V θ (z h) (budget h) h) ∧
        ∀ h, ValidHistory q V h → ValidState (z h) → 0 ≤ budget h →
          ∀ η : Fin n → ℝ,
            let l := loss q V (z h) η
            let x := allocation q V (z h) η (rollingCap q h) (budget h)
            (ratioOrder q V l).Pairwise (fun i j => l i / q.cost i ≤ l j / q.cost j) ∧
            Feasible q V (rollingCap q h) (budget h) x ∧
            (∀ y, Feasible q V (rollingCap q h) (budget h) y →
              objective V l x ≤ objective V l y) ∧
            ∀ y : Fin n → Fin 3,
              ValidHistory q V (Fin.snoc h (η, x, y)) ∧
              (∀ i, successes (Fin.snoc h (η, x, y)) i = successes h i +
                (if y i = 1 then 1 else 0)) ∧
              (∀ i, failures (Fin.snoc h (η, x, y)) i = failures h i +
                (if y i = 2 then 1 else 0)))

end WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted
