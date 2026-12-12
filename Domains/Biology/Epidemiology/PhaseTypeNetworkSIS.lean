/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Networked SIS spreading with phase-type transmission and recovery times

On an undirected, unweighted graph with adjacency matrix `A` on `n` nodes, an infected node
`i` recovers after a random recovery time and, while infected, attempts to infect each
neighbour `j` at the successive times of a renewal process; an attempt on an infected
neighbour has no effect (the generalized networked SIS model of Ogura and Preciado).
Transmission times (the inter-attempt times) follow a phase-type distribution `(φ, T)` with
`p` transient phases and recovery times a phase-type distribution `(ψ, R)` with `q` transient
phases.

## Conventions

A phase-type clock is the absorption time of a finite Markov chain, so the whole process is a
finite continuous-time Markov chain (Theorem 4.3 and Corollary 4.6 of the source, proved there
to represent the model exactly). Here the model is *defined* by that chain, without proving the
equivalence: a `Config` records, for every ordered pair `(j, i)`, the phase of the transmission
clock of `i` towards `j` (`none` when the clock is not running) and, for every node `i`, the
phase of its recovery clock (`none` when `i` is susceptible). The four kinds of jumps of the
source's stochastic differential equations are the events of `Event`: a phase change of a
transmission clock (rate `T_{mm'}`) or of a recovery clock (rate `R_{ℓℓ'}`); a transmission
attempt of `i` on a neighbour `j` (rate `b_m = -∑_{m'} T_{mm'}` in phase `m`), which restarts
that clock with a phase drawn from `φ` and, if `j` is susceptible, infects `j`, starting its
recovery clock with a phase drawn from `ψ` and the clocks of `j` towards its neighbours with
phases drawn from `φ`; and a recovery of `i` (rate `d_ℓ = -∑_{ℓ'} R_{ℓℓ'}` in phase `ℓ`), which
stops every clock of `i`. The random phases are the coordinates of a `Draws`, with the product
law `drawWeight`, so a jump has a deterministic result `eventResult` once the draws are given.
The configurations that no initial configuration reaches (a clock running at a susceptible
node, for instance) belong to the state space `Config` but play no role.

The expected number of infected nodes at time `t`, `expectedInfected`, is read from the
transition function `exp (t • Q)` of the chain (`ProbabilityTheory.ctmcTransition`) and the
initial law of `initialLaw`: nodes outside the initially infected set `V₀` have no running
clock, and each node `i ∈ V₀` starts with its recovery clock and each of its transmission
clocks in independent phases drawn from `ψ` and `φ`. The exponential decay rate `decayRate` is
`-sup_{V₀} limsup_{t → ∞} (1/t) log ∑_i E[z_i(t)]`, with values in `EReal`, over the nonempty
initially infected sets (the empty set gives `log 0 = -∞` and does not affect the supremum).

## Main definitions

* `PhaseType p`: a phase-type distribution `(φ, T)`, with `exit` the exit-rate vector
  `b = -T 1`; `PhaseType.exponential β`: the exponential distribution of rate `β`.
* `IsAdjacency A`: `A` is the adjacency matrix of an undirected, unweighted graph.
* `Config`, `Draws`, `Event`, `eventRate`, `eventResult`, `generator`: the Markov chain.
* `expectedInfected`, `decayRate`: the expected number of infected nodes and the exponential
  decay rate.
* `spectralAbscissa M`: the largest real part of an eigenvalue of `M`.
* `boundMatrix`: the `(n p q) × (n p q)` matrix
  `𝒜 = (φ bᵀ) ⊗ A ⊗ (ψ 1_qᵀ) + I_{np} ⊗ Rᵀ + (Tᵀ + φ bᵀ) ⊗ I_{nq}` (Kronecker products with the
  phase of the transmission clock first, then the node, then the phase of the recovery clock).
* `exponentialTransmissionMatrix`: `β A ⊗ (ψ 1_qᵀ) + I_n ⊗ Rᵀ`.

## Main results

* `sum_drawWeight`: the product law of the draws is a probability law.
* `isRateMatrix_generator`: the generator is a rate matrix (nonnegative off-diagonal entries,
  rows summing to `0`), so `ctmcTransition` of it is the transition function of a Markov chain.

## References

* M. Ogura and V. M. Preciado, *Stability of SIS spreading processes in networks with
  non-Markovian transmission and recovery*, IEEE Transactions on Control of Network Systems 7
  (2020) 349–359, doi:10.1109/TCNS.2019.2905131 (arXiv:1606.08518): Definitions 3.1 and 3.3,
  Assumption 3.4, Theorem 4.3, Corollary 4.6, Theorem 5.2 and Corollary 5.3.
-/

@[expose] public section

open Finset Matrix Filter ProbabilityTheory

namespace Domains.Biology.Epidemiology.PhaseTypeNetworkSIS

/-- **A phase-type distribution** `(φ, T)` with `p` transient phases: the law of the time to
absorption of a Markov chain on `p` transient phases and one absorbing state, with initial law
`φ` on the transient phases and transient generator `T`, an invertible Metzler matrix (nonnegative
off-diagonal entries) with nonpositive row sums. The exit rates are `b = -T 1`
(`PhaseType.exit`).

Source: M. Ogura and V. M. Preciado, "Stability of SIS spreading processes in networks with
non-Markovian transmission and recovery", IEEE Transactions on Control of Network Systems 7
(2020) 349–359, Section 3.2 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
structure PhaseType (p : ℕ) where
  /-- The initial law `φ` on the transient phases. -/
  init : Fin p → ℝ
  /-- The transient generator `T`. -/
  gen : Matrix (Fin p) (Fin p) ℝ
  /-- The initial law is nonnegative. -/
  init_nonneg : ∀ m, 0 ≤ init m
  /-- The initial law is a probability vector. -/
  sum_init : ∑ m, init m = 1
  /-- `T` is a Metzler matrix. -/
  gen_nonneg : ∀ m m', m ≠ m' → 0 ≤ gen m m'
  /-- The row sums of `T` are nonpositive. -/
  sum_gen_nonpos : ∀ m, ∑ m', gen m m' ≤ 0
  /-- `T` is invertible. -/
  det_ne_zero : gen.det ≠ 0

/-- **The exit rates** `b = -T 1` of a phase-type distribution: `b_m` is the rate of absorption
from the phase `m`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Section 3.2 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def PhaseType.exit {p : ℕ} (P : PhaseType p) (m : Fin p) : ℝ :=
  -∑ m', P.gen m m'

/-- **The exponential distribution of rate `β > 0`** as a phase-type distribution with one phase:
`φ = 1` and `T = -β`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Section 3.2 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def PhaseType.exponential (β : ℝ) (hβ : 0 < β) : PhaseType 1 where
  init _ := 1
  gen := Matrix.of fun _ _ => -β
  init_nonneg _ := zero_le_one
  sum_init := by simp
  gen_nonneg m m' h := absurd (Subsingleton.elim m m') h
  sum_gen_nonpos _ := by simp [hβ.le]
  det_ne_zero := by
    rw [Matrix.det_unique]
    simp [hβ.ne']

/-- **The adjacency matrix of an undirected, unweighted graph**: symmetric, with entries `0` or
`1` and zero diagonal (no loops). -/
structure IsAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The graph is undirected. -/
  symm : ∀ i j, A i j = A j i
  /-- The graph is unweighted. -/
  zero_or_one : ∀ i j, A i j = 0 ∨ A i j = 1
  /-- There are no loops. -/
  diag : ∀ i, A i i = 0

/-- **Configurations of the Markov chain.** `c.1 j i` is the phase of the clock of transmission
attempts of the infected node `i` towards its neighbour `j` (`none` when `i` is not infected),
and `c.2 i` is the phase of the recovery clock of `i` (`none` when `i` is susceptible). These are
the processes `x^{ji}` and `y^i` of the source. -/
abbrev Config (n p q : ℕ) : Type := (Fin n → Fin n → Option (Fin p)) × (Fin n → Option (Fin q))

/-- **The random phases a jump may draw**: a phase of the transmission clock for every ordered
pair `(j, i)` and a phase of the recovery clock for every node. -/
abbrev Draws (n p q : ℕ) : Type := (Fin n → Fin n → Fin p) × (Fin n → Fin q)

/-- **The product law of the draws**: the phase of each transmission clock follows `φ` and
that of each recovery clock follows `ψ`, independently. -/
noncomputable def drawWeight {n p q : ℕ} (Φ : PhaseType p) (Ψ : PhaseType q)
    (ω : Draws n p q) : ℝ :=
  (∏ j, ∏ i, Φ.init (ω.1 j i)) * ∏ i, Ψ.init (ω.2 i)

/-- **The kinds of jumps of the chain**: a phase change of the transmission clock of `i` towards
`j` (from `m` to `m'`), a phase change of the recovery clock of `i` (from `ℓ` to `ℓ'`), a
transmission attempt of `i` on `j`, and a recovery of `i`. -/
abbrev Event (n p q : ℕ) : Type :=
  (Fin n × Fin n × Fin p × Fin p) ⊕ (Fin n × Fin q × Fin q) ⊕ (Fin n × Fin n) ⊕ Fin n

open Classical in
/-- **The rate of an event** in a configuration. In the event `(j, i, m, m')` the clock of `i`
towards the neighbour `j` is in phase `m` and moves to `m'` at rate `T_{mm'}`; in `(i, ℓ, ℓ')` the
recovery clock of `i` moves from `ℓ` to `ℓ'` at rate `R_{ℓℓ'}`; in `(j, i)` (with `j` a neighbour
of `i`) the transmission attempt happens at rate `b_m` when the clock is in phase `m`; in `i`
the recovery happens at rate `d_ℓ` when the recovery clock is in phase `ℓ`. Events that are
not enabled have rate `0`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Theorem 4.3 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def eventRate {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) (c : Config n p q) : Event n p q → ℝ
  | .inl (j, i, m, m') => if A i j = 1 ∧ m ≠ m' ∧ c.1 j i = some m then Φ.gen m m' else 0
  | .inr (.inl (i, ℓ, ℓ')) => if ℓ ≠ ℓ' ∧ c.2 i = some ℓ then Ψ.gen ℓ ℓ' else 0
  | .inr (.inr (.inl (j, i))) =>
      if A i j = 1 then (match c.1 j i with | some m => Φ.exit m | none => 0) else 0
  | .inr (.inr (.inr i)) => match c.2 i with | some ℓ => Ψ.exit ℓ | none => 0

open Classical in
/-- **The result of an event** in a configuration, for given draws of the new phases. A phase
change sets the phase; a transmission attempt of `i` on `j` restarts the clock with the drawn
phase and, if `j` is susceptible, infects `j`: its recovery clock and each of its transmission
clocks start with the drawn phases; a recovery of `i` stops its recovery clock and all its
transmission clocks. -/
noncomputable def eventResult {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Config n p q)
    (ω : Draws n p q) : Event n p q → Config n p q
  | .inl (j, i, _, m') => (Function.update c.1 j (Function.update (c.1 j) i (some m')), c.2)
  | .inr (.inl (i, _, ℓ')) => (c.1, Function.update c.2 i (some ℓ'))
  | .inr (.inr (.inl (j, i))) =>
      if c.2 j = none then
        (fun k l => if l = i ∧ k = j then some (ω.1 j i)
          else if l = j ∧ A j k = 1 then some (ω.1 k j) else c.1 k l,
          Function.update c.2 j (some (ω.2 j)))
      else (fun k l => if l = i ∧ k = j then some (ω.1 j i) else c.1 k l, c.2)
  | .inr (.inr (.inr i)) => (fun k l => if l = i then none else c.1 k l, Function.update c.2 i none)

open Classical in
/-- **The generator** `Q` of the Markov chain: `Q c c'` is the total rate of the jumps from `c`
to `c'` (the sum over events of the rate times the probability of the draws that give `c'`) for
`c ≠ c'`, and minus the total rate on the diagonal. -/
noncomputable def generator {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) (c c' : Config n p q) : ℝ :=
  (∑ e : Event n p q, eventRate A Φ Ψ c e *
      ∑ ω : Draws n p q, if eventResult A c ω e = c' then drawWeight Φ Ψ ω else 0) -
    if c = c' then ∑ e : Event n p q, eventRate A Φ Ψ c e else 0

open Classical in
/-- **The initial configuration** for an initially infected set `V₀` and draws `ω`: each node of
`V₀` is infected, with its recovery clock in the drawn phase and its clocks towards its
neighbours in the drawn phases; no other clock runs. -/
noncomputable def initialConfig {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V₀ : Finset (Fin n))
    (ω : Draws n p q) : Config n p q :=
  (fun j i => if i ∈ V₀ ∧ A i j = 1 then some (ω.1 j i) else none,
    fun i => if i ∈ V₀ then some (ω.2 i) else none)

open Classical in
/-- **The initial law** on configurations for the initially infected set `V₀`. -/
noncomputable def initialLaw {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) (V₀ : Finset (Fin n)) (c : Config n p q) : ℝ :=
  ∑ ω : Draws n p q, if initialConfig A V₀ ω = c then drawWeight Φ Ψ ω else 0

open Classical in
/-- **The expected infection indicator** `E[z_i(t)]`: the probability that node `i` is infected
at time `t` for the chain with generator `generator A Φ Ψ` started from `initialLaw A Φ Ψ V₀`. -/
noncomputable def expectedInfectedAt {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Φ : PhaseType p) (Ψ : PhaseType q) (V₀ : Finset (Fin n)) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ c : Config n p q, initialLaw A Φ Ψ V₀ c *
    ∑ c' : Config n p q, ctmcTransition (Matrix.of (generator A Φ Ψ)) t c c' *
      if (c'.2 i).isSome then 1 else 0

/-- **The expected number of infected nodes** `∑_i E[z_i(t)]` at time `t`, for the initially
infected set `V₀`. -/
noncomputable def expectedInfected {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) (V₀ : Finset (Fin n)) (t : ℝ) : ℝ :=
  ∑ i, expectedInfectedAt A Φ Ψ V₀ i t

/-- **The exponential decay rate** `λ = -sup_{V₀} limsup_{t → ∞} (1/t) log ∑_i E[z_i(t)]` of the
model, with values in `EReal`; the supremum is over the nonempty initially infected sets `V₀`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Definition 3.3 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def decayRate {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) : EReal :=
  -⨆ V₀ : {S : Finset (Fin n) // S.Nonempty},
    limsup (fun t : ℝ => ((Real.log (expectedInfected A Φ Ψ V₀.1 t) / t : ℝ) : EReal)) atTop

/-- **The spectral abscissa** `η(M)` of a real square matrix: the largest real part of an
eigenvalue of `M` (over `ℂ`). -/
noncomputable def spectralAbscissa {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z : ℂ => z.re) '' spectrum ℂ (M.map (algebraMap ℝ ℂ)))

open Classical in
/-- **The bound matrix** `𝒜 = (φ bᵀ) ⊗ A ⊗ (ψ 1_qᵀ) + I_{np} ⊗ Rᵀ + (Tᵀ + φ bᵀ) ⊗ I_{nq}`
of size `n p q`, with rows and columns indexed by (phase of the transmission clock, node, phase
of the recovery clock): its entry at `((m, a, ℓ), (m', a', ℓ'))` is
`φ_m b_{m'} A_{aa'} ψ_ℓ + [m = m' ∧ a = a'] R_{ℓ'ℓ} + (T_{m'm} + φ_m b_{m'}) [a = a' ∧ ℓ = ℓ']`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Theorem 5.2 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def boundMatrix {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p)
    (Ψ : PhaseType q) : Matrix (Fin p × Fin n × Fin q) (Fin p × Fin n × Fin q) ℝ :=
  Matrix.of fun x y =>
    Φ.init x.1 * Φ.exit y.1 * A x.2.1 y.2.1 * Ψ.init x.2.2 +
      (if x.1 = y.1 ∧ x.2.1 = y.2.1 then Ψ.gen y.2.2 x.2.2 else 0) +
      (Φ.gen y.1 x.1 + Φ.init x.1 * Φ.exit y.1) * (if x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 then 1 else 0)

open Classical in
/-- **The bound matrix for exponential transmission times** of rate `β`:
`β A ⊗ (ψ 1_qᵀ) + I_n ⊗ Rᵀ`, of size `n q`, with entry
`β A_{aa'} ψ_ℓ + [a = a'] R_{ℓ'ℓ}` at `((a, ℓ), (a', ℓ'))`.

Source: Ogura and Preciado, IEEE Transactions on Control of Network Systems 7 (2020) 349–359,
Corollary 5.3 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
noncomputable def exponentialTransmissionMatrix {n q : ℕ} (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ψ : PhaseType q) : Matrix (Fin n × Fin q) (Fin n × Fin q) ℝ :=
  Matrix.of fun x y =>
    β * A x.1 y.1 * Ψ.init x.2 + if x.1 = y.1 then Ψ.gen y.2 x.2 else 0

section RateMatrix

variable {n p q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Φ : PhaseType p) (Ψ : PhaseType q)

/-- The weights of the draws are nonnegative. -/
theorem drawWeight_nonneg (ω : Draws n p q) : 0 ≤ drawWeight Φ Ψ ω :=
  mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => Φ.init_nonneg _)
    (prod_nonneg fun _ _ => Ψ.init_nonneg _)

/-- The weights of the draws sum to `1`: they form a probability law. -/
theorem sum_drawWeight : ∑ ω : Draws n p q, drawWeight Φ Ψ ω = 1 := by
  unfold drawWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hΨ : ∑ g : Fin n → Fin q, ∏ i, Ψ.init (g i) = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin q)))
      (fun _ ℓ => Ψ.init ℓ)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [Ψ.sum_init]
  have hΦ : ∑ f : Fin n → Fin n → Fin p, ∏ j, ∏ i, Φ.init (f j i) = 1 := by
    have h1 : ∀ j : Fin n, ∑ h : Fin n → Fin p, ∏ i, Φ.init (h i) = 1 := by
      intro _
      have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin p)))
        (fun _ m => Φ.init m)
      rw [Fintype.piFinset_univ] at this
      rw [← this]
      simp [Φ.sum_init]
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n → Fin p)))
      (fun _ h => ∏ i, Φ.init (h i))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    exact Finset.prod_eq_one fun j _ => h1 j
  rw [hΦ, hΨ, one_mul]

open Classical in
/-- The rates of the events are nonnegative. -/
theorem eventRate_nonneg (c : Config n p q) (e : Event n p q) : 0 ≤ eventRate A Φ Ψ c e := by
  have hexit : ∀ m, 0 ≤ Φ.exit m := fun m => neg_nonneg.mpr (Φ.sum_gen_nonpos m)
  have hexit' : ∀ ℓ, 0 ≤ Ψ.exit ℓ := fun ℓ => neg_nonneg.mpr (Ψ.sum_gen_nonpos ℓ)
  rcases e with ⟨j, i, m, m'⟩ | ⟨i, ℓ, ℓ'⟩ | ⟨j, i⟩ | i
  · simp only [eventRate]
    split_ifs with h
    · exact Φ.gen_nonneg m m' h.2.1
    · exact le_rfl
  · simp only [eventRate]
    split_ifs with h
    · exact Ψ.gen_nonneg ℓ ℓ' h.1
    · exact le_rfl
  · simp only [eventRate]
    split_ifs
    · cases c.1 j i
      · exact le_rfl
      · exact hexit _
    · exact le_rfl
  · simp only [eventRate]
    cases c.2 i
    · exact le_rfl
    · exact hexit' _

open Classical in
/-- **The generator is a rate matrix**: its off-diagonal entries are nonnegative and its rows
sum to `0`, so it generates a continuous-time Markov chain. -/
theorem isRateMatrix_generator : IsRateMatrix (Matrix.of (generator A Φ Ψ)) where
  nonneg_of_ne c c' h := by
    simp only [Matrix.of_apply, generator, h, ↓reduceIte, sub_zero]
    exact sum_nonneg fun e _ => mul_nonneg (eventRate_nonneg A Φ Ψ c e)
      (sum_nonneg fun ω _ => by split_ifs; exacts [drawWeight_nonneg Φ Ψ ω, le_rfl])
  sum_row c := by
    simp only [Matrix.of_apply, generator, Finset.sum_sub_distrib]
    have h1 : ∑ c' : Config n p q, ∑ e : Event n p q, eventRate A Φ Ψ c e *
        ∑ ω : Draws n p q, (if eventResult A c ω e = c' then drawWeight Φ Ψ ω else 0) =
        ∑ e : Event n p q, eventRate A Φ Ψ c e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [sum_drawWeight]
    rw [h1]
    simp

end RateMatrix

end Domains.Biology.Epidemiology.PhaseTypeNetworkSIS
