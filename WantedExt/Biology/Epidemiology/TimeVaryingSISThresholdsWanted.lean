/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.Dynamics.FixedPointStability

/-!
# Epidemic thresholds of SIS dynamics on time-varying networks

`n` individuals follow SIS dynamics with homogeneous infection parameter `β` (the per-contact
infection rate or probability, written `λ` in the sources) and recovery parameter `μ` on a contact
network that changes in time. Zino and Cao survey three regimes with explicit thresholds; this
module states them as one wanted theorem, `sis_epidemicThresholds_timeVarying`.

* **Annealed regime** (Zino and Cao, §3.1, Theorem 4). The network changes much faster than the
  epidemic and is replaced by its average network `Ā` (their (18)), on which the network SIS model
  `x_i' = β (1 - x_i) ∑_j ā_ij x_j - μ x_i` (their (6)) runs; this is the vector field
  `MathlibExt.Biology.Ecology.LevinsNetwork.field (β • Ā) (fun _ => μ)`. For an uncorrelated average
  network, `ā_ij ∝ k̄_i k̄_j` with `k̄_i = ∑_j ā_ij`, the disease-free equilibrium is asymptotically
  stable if `β / μ < ⟨k̄⟩ / ⟨k̄²⟩` and unstable if `β / μ > ⟨k̄⟩ / ⟨k̄²⟩`, both relative to the
  states in `[0, 1]ⁿ`. For a degree distribution
  with a power-law tail of exponent in `(2, 3]`, `⟨k²⟩ = ∞` and the threshold computed with a
  degree cutoff tends to `0` as the cutoff grows.
* **Periodic switching** (Zino and Cao, §3.2, (21); Prakash, Tong, Valler, Faloutsos and
  Faloutsos, §4, Theorem 2). The graphs `G_t` repeat with period `T` and the discrete-time SIS
  model `x_i(t + 1) = 1 - μ x_i(t) - (1 - x_i(t)) ∏_j (1 - β a_ij(t) x_j(t))` runs on them.
  The disease-free state is asymptotically stable and the infection dies out exponentially fast if
  the spectral radius of the system matrix `P = ∏_t ((1 - μ) I + β A_t)` is below `1`, and it is
  unstable if that spectral radius exceeds `1`.
* **Activity-driven networks** (Zino and Cao, §3.3, Theorem 5, after Perra, Gonçalves,
  Pastor-Satorras and Vespignani). At each step every individual `i` activates with probability
  `a_i` and, if active, links to `m` other individuals chosen uniformly at random; the links last
  one step. For the stochastic discrete-time SIS epidemic on these networks, with
  `σ_ADN = 1 / (m (⟨a⟩ + √⟨a²⟩))`, the epidemic is quickly eradicated with probability tending to
  `1` as `n → ∞` if `β / μ < σ_ADN`, and, for a recovery probability `μ < 1`, it lasts
  exponentially long in `n` with probability tending to `1` if `β / μ > σ_ADN`.

## Conventions

* States are vectors `x : Fin n → ℝ` with the sup norm; the biologically meaningful states form the
  box `[0, 1]ⁿ = Set.Icc 0 1`.
* Spectral radii of real matrices are taken over `ℂ`, as
  `spectralRadius ℂ (P.map (algebraMap ℝ ℂ))`, the largest modulus of a complex eigenvalue (a value
  in `ℝ≥0∞`).
* The stochastic epidemic on activity-driven networks is a Markov chain on the infected sets
  `S : Finset (Fin n)`, given by its transition matrix `adnSISTransition`. The empty set is
  absorbing, so `(adnSISTransition m a β μ ^ k) S₀ ∅`, the probability of being in `∅` after `k`
  steps from `S₀`, is the probability that the eradication time is at most `k`. Following Zino and
  Cao's §2.3, "quickly eradicated" means eradication time at most `(ln n)^α` for every `α > 1`,
  and "endemic" means eradication time exponentially large in `n`.

## References

* L. Zino and M. Cao, "Analysis, prediction, and control of epidemics: a survey from scalar to
  dynamic network models", IEEE Circuits and Systems Magazine 21 (2021), 4–23,
  doi:10.1109/MCAS.2021.3118100; arXiv:2103.00181, §2.2 ((6)), §2.3 (eradication times), §2.4
  ((17)) and §3 ((18)–(22), Theorems 4 and 5).
* B. A. Prakash, H. Tong, N. Valler, M. Faloutsos and C. Faloutsos, "Virus propagation on
  time-varying networks: theory and immunization algorithms", ECML PKDD 2010, Lecture Notes in
  Computer Science 6323, 99–114, doi:10.1007/978-3-642-15939-8_7, §4.1 ((1)–(8)) and Theorem 2.
* N. Perra, B. Gonçalves, R. Pastor-Satorras and A. Vespignani, "Activity driven modeling of time
  varying networks", Scientific Reports 2 (2012), 469, doi:10.1038/srep00469 (the activity-driven
  model and its epidemic threshold (10)).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TimeVaryingSISThresholdsWanted

open Filter Topology Finset MathlibExt.Biology.Ecology MathlibExt.Dynamics.FixedPointStability
open scoped ENNReal

variable {n : ℕ}

/-! ### The annealed regime -/

/-- **Lyapunov stability of an equilibrium of an ODE, relative to a set.** For every `ε > 0` there
is `r > 0` such that every forward solution `x` of `x' = f(x)`
(`MathlibExt.Analysis.ODE.IsForwardSolution`, a solution on all of `[0, ∞)`) with `x 0 ∈ D` and
`‖x 0 - xs‖ < r` satisfies `‖x t - xs‖ < ε` for all `t ≥ 0`. The equilibrium is *unstable*
relative to `D` when this fails. With `D` the whole space this is
`MathlibExt.Analysis.ODE.IsLyapunovStable`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1,
with the equilibrium shifted from the origin to `xs` and the initial states restricted to `D`. -/
def IsODELyapunovStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (xs : E) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, MathlibExt.Analysis.ODE.IsForwardSolution f x → x 0 ∈ D →
    ‖x 0 - xs‖ < r → ∀ t, 0 ≤ t → ‖x t - xs‖ < ε

/-- **Local asymptotic stability of an equilibrium of an ODE, relative to a set.** `xs` is
Lyapunov stable for `x' = f(x)` relative to `D` (`IsODELyapunovStableOn`), and there is `r > 0`
such that every forward solution `x` (`MathlibExt.Analysis.ODE.IsForwardSolution`) with
`x 0 ∈ D` and `‖x 0 - xs‖ < r` tends to `xs` as `t → ∞`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(stable and asymptotically stable equilibria), with the equilibrium shifted from the origin to
`xs` and the initial states restricted to `D`. -/
def IsODELocallyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (xs : E) : Prop :=
  IsODELyapunovStableOn f D xs ∧
    ∃ r > 0, ∀ x : ℝ → E, MathlibExt.Analysis.ODE.IsForwardSolution f x → x 0 ∈ D →
      ‖x 0 - xs‖ < r → Tendsto x atTop (𝓝 xs)

/-- **Degree of a node of a weighted network.** For a weighted adjacency matrix `A`, the degree
`k_i = ∑_j a_ij` of node `i`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §2.1 (the weighted degree `k_i = ∑_j a_ij`). -/
def degree (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, A i j

/-- **Annealed epidemic threshold.** For a weighted network `A` on `n` nodes, the ratio
`σ_ann = ⟨k⟩ / ⟨k²⟩` of the mean degree `⟨k⟩ = (1/n) ∑_i k_i` to the second moment
`⟨k²⟩ = (1/n) ∑_i k_i²` of the degrees `k_i = degree A i`. It is `0` when all degrees vanish
(division by zero is `0`).

Source: L. Zino and M. Cao, arXiv:2103.00181, §3.1, (19)–(20). -/
noncomputable def annealedThreshold (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((∑ i, degree A i) / n) / ((∑ i, degree A i ^ 2) / n)

/-! ### Periodic switching -/

open Classical in
/-- **One step of the discrete-time SIS model on a graph.** For a simple graph `G` on the
individuals `Fin n`, with adjacency matrix `(a_ij) = G.adjMatrix ℝ`, per-contact infection
probability `β` and recovery probability `μ`, the infection probabilities are updated by
`x_i ↦ 1 - μ x_i - (1 - x_i) ∏_j (1 - β a_ij x_j)`.

Source: B. A. Prakash, H. Tong, N. Valler, M. Faloutsos and C. Faloutsos, ECML PKDD 2010, §4.1,
(1)–(4) (with `β` the transmission and `δ = μ` the curing probability). -/
noncomputable def sisStep (G : SimpleGraph (Fin n)) (β μ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 1 - μ * x i - (1 - x i) * ∏ j, (1 - β * G.adjMatrix ℝ i j * x j)

/-- **Trajectory of the switching SIS model.** For graphs `G t`, `t : ℕ`, the state
`switchingTrajectory G β μ s k x` after `k` steps of the discrete-time SIS model started at time
`s` from `x`: it is `x` for `k = 0`, and step `k + 1` applies `sisStep (G (s + k)) β μ`, so that
`x(t + 1) = sisStep (G t) β μ (x t)` with `x(s) = x`.

Source: B. A. Prakash, H. Tong, N. Valler, M. Faloutsos and C. Faloutsos, ECML PKDD 2010, §4.1,
(5)–(6) (the alternating maps `g₁`, `g₂`, here for any sequence of graphs). -/
noncomputable def switchingTrajectory (G : ℕ → SimpleGraph (Fin n)) (β μ : ℝ) (s : ℕ) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, x => x
  | k + 1, x => sisStep (G (s + k)) β μ (switchingTrajectory G β μ s k x)

open Classical in
/-- **System matrix of the periodically switching SIS model.** For graphs `G 0, …, G (T - 1)` with
adjacency matrices `A_t = (G t).adjMatrix ℝ`, the product
`P = ∏_{t=0}^{T-1} ((1 - μ) I + β A_t)`, the factors multiplied from left to right in the order
`t = 0, 1, …, T - 1`. Its spectral radius does not depend on that order: the factors are
symmetric, and reversing the product transposes it.

Source: L. Zino and M. Cao, arXiv:2103.00181, §3.2, (21); B. A. Prakash, H. Tong, N. Valler,
M. Faloutsos and C. Faloutsos, ECML PKDD 2010, Theorem 2 (the system matrix `S = ∏_i S_i`,
`S_i = (1 - δ) I + β A_i`). -/
noncomputable def systemMatrix (G : ℕ → SimpleGraph (Fin n)) (β μ : ℝ) (T : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun t : Fin T => (1 - μ) • (1 : Matrix (Fin n) (Fin n) ℝ) + β • (G t).adjMatrix ℝ).prod

/-! ### Activity-driven networks -/

/-- **Link choice of one individual in an activity-driven network.** The probability that
individual `i` chooses the set `s` of individuals it links to in one step: with probability
`1 - a_i` it is inactive and `s = ∅`; with probability `a_i` it is active and `s` is a uniformly
random `m`-element set of other individuals, each with probability `a_i / C(n - 1, m)`. For
`1 ≤ m ≤ n - 1` these weights over all `s` sum to `1`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §3.3 (steps i)–iv) of the generation of an
activity-driven network); N. Perra, B. Gonçalves, R. Pastor-Satorras and A. Vespignani,
Scientific Reports 2 (2012), 469. -/
noncomputable def linkChoiceWeight (m : ℕ) (a : Fin n → ℝ) (i : Fin n) (s : Finset (Fin n)) :
    ℝ :=
  (if s = ∅ then 1 - a i else 0) +
    (if s ∈ (univ.erase i).powersetCard m then a i / ((n - 1).choose m : ℝ) else 0)

/-- **SIS transition given the links of one step.** When each individual `j` has linked to the set
`s j` (so that `j` and `k` are in contact when `k ∈ s j` or `j ∈ s k`), the probability that the
infected set `S` becomes `S'`: independently, an infected individual recovers with probability `μ`
and stays infected otherwise, and a susceptible individual with `d` infected contacts becomes
infected with probability `1 - (1 - β) ^ d`, each contact transmitting independently with
probability `β`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §2.4, (17), and §3.3 (the SIS model on an
activity-driven network). -/
noncomputable def sisTransitionGiven (β μ : ℝ) (s : Fin n → Finset (Fin n))
    (S S' : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ S then (if i ∈ S' then 1 - μ else μ)
    else (if i ∈ S' then 1 - (1 - β) ^ (S.filter fun k => k ∈ s i ∨ i ∈ s k).card
      else (1 - β) ^ (S.filter fun k => k ∈ s i ∨ i ∈ s k).card)

/-- **Transition matrix of the SIS epidemic on an activity-driven network.** The entry at
`(S, S')` is the probability that the infected set `S` becomes `S'` in one step: the links
`s : Fin n → Finset (Fin n)` of the step are drawn independently across individuals with
probabilities `linkChoiceWeight m a i (s i)` (every individual `i` activates with probability
`a_i` and, if active, links to `m` other individuals chosen uniformly at random), and the epidemic
then moves with probability `sisTransitionGiven β μ s S S'`. Links are redrawn independently at
every step, so the epidemic is the Markov chain with this transition matrix. It is a stochastic
matrix when `1 ≤ m ≤ n - 1`, every `a_i ∈ [0, 1]` and `β, μ ∈ [0, 1]`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §3.3 and Theorem 5; N. Perra, B. Gonçalves,
R. Pastor-Satorras and A. Vespignani, Scientific Reports 2 (2012), 469. -/
noncomputable def adnSISTransition (m : ℕ) (a : Fin n → ℝ) (β μ : ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S S' => ∑ s : Fin n → Finset (Fin n),
    (∏ i, linkChoiceWeight m a i (s i)) * sisTransitionGiven β μ s S S'

/-- **Probability of eradication by step `k` on an activity-driven network.** The probability that
the SIS epidemic of `adnSISTransition m a β μ`, started from the infected set `S₀`, has no infected
individual after `k` steps. The empty set is absorbing, so this is the probability that the
eradication time `min {t | X(t) = ∅}` is at most `k`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §2.3, (13) (the eradication time). -/
noncomputable def eradicationProb (m : ℕ) (a : Fin n → ℝ) (β μ : ℝ) (k : ℕ)
    (S₀ : Finset (Fin n)) : ℝ :=
  (adnSISTransition m a β μ ^ k) S₀ ∅

/-- **Activity-driven epidemic threshold.** `σ_ADN = 1 / (m (⟨a⟩ + √⟨a²⟩))` for links per
activation `m` and activity moments `⟨a⟩`, `⟨a²⟩`.

Source: L. Zino and M. Cao, arXiv:2103.00181, §3.3, (22); N. Perra, B. Gonçalves,
R. Pastor-Satorras and A. Vespignani, Scientific Reports 2 (2012), 469, (10). -/
noncomputable def adnThreshold (m : ℕ) (a₁ a₂ : ℝ) : ℝ :=
  1 / (m * (a₁ + √a₂))

/-! ### The thresholds -/

open Classical in
/-- **Epidemic thresholds of SIS dynamics on time-varying networks** (L. Zino and M. Cao,
arXiv:2103.00181, Theorems 4 and 5 and §3.2; B. A. Prakash et al., ECML PKDD 2010, Theorem 2).
The statement is the conjunction of four parts.

1. *Annealed regime.* Let `Ā` be an `n × n` matrix with nonnegative entries (the average network)
   with degrees `k̄_i = ∑_j ā_ij` (`degree`), uncorrelated: `ā_ij = c k̄_i k̄_j` for some constant
   `c`, with `∑_i k̄_i > 0`; let `β ≥ 0` and `μ > 0`. For the network SIS model
   `x_i' = β (1 - x_i) ∑_j ā_ij x_j - μ x_i` (`LevinsNetwork.field (β • Ā) (fun _ => μ)`), with
   initial states in `[0, 1]ⁿ`, the disease-free equilibrium `0` is locally asymptotically stable
   relative to `[0, 1]ⁿ` (`IsODELocallyAsymptoticallyStableOn`) if `β / μ < ⟨k̄⟩ / ⟨k̄²⟩`
   (`annealedThreshold`), and it is not Lyapunov stable relative to `[0, 1]ⁿ`
   (`IsODELyapunovStableOn`) if `β / μ > ⟨k̄⟩ / ⟨k̄²⟩`. This is stated for every number `n` of
   individuals; the source states it in the limit `n → ∞` and does not prove the form for every
   `n`.
2. *Scale-free degrees.* Let `p` be a degree distribution (`p_k ≥ 0`, `∑_k p_k = 1`) with
   `p_k k^γ → C` as `k → ∞` for some `C > 0` and `2 < γ ≤ 3`. Then the mean degree `∑_k k p_k` is
   finite, the second moment `∑_k k² p_k` is infinite, and the threshold
   `(∑_{k ≤ K} k p_k) / (∑_{k ≤ K} k² p_k)` of the degree distribution cut off at `K` tends to
   `0` as `K → ∞`. The two hypotheses that make `p` a distribution are the source's setting; the
   conclusions do not use them. The source says that `⟨k̄²⟩` diverges and the threshold vanishes
   as `n → ∞` for such networks, and does not prove this form with a degree cutoff.
3. *Periodic switching.* Let `T > 0`, let `G t` be simple graphs on `Fin n` with
   `G (t + T) = G t` for all `t`, and let `β, μ ∈ [0, 1]`. If the spectral radius of the system
   matrix `P = ∏_{t=0}^{T-1} ((1 - μ) I + β A_t)` (`systemMatrix`) is `< 1`, then for every
   starting time `s` the disease-free state `0` is locally asymptotically stable relative to
   `[0, 1]ⁿ` for the map `x ↦ x(s + T)` over one period (`IsLocallyAsymptoticallyStableOn`), and
   the infection dies out exponentially fast from every initial state: there are `C` and
   `0 ≤ r < 1` with `‖x(s + k)‖ ≤ C r^k ‖x(s)‖` for all `x(s) ∈ [0, 1]ⁿ` and all `k`. If the
   spectral radius is `> 1`, then for every starting time `s`, `0` is not Lyapunov stable relative
   to `[0, 1]ⁿ` for that one-period map: the disease-free state becomes unstable, which is how
   Zino and Cao state that the disease becomes endemic. Prakash et al. prove the first case; the
   sources do not prove the second.
4. *Activity-driven networks.* Let `m ≥ 1`, let `a n : Fin n → ℝ` be the activities of the `n`
   individuals, all in `[0, 1]`, whose empirical moments `(1/n) ∑_i a_i` and `(1/n) ∑_i a_i²`
   tend to `⟨a⟩ > 0` and `⟨a²⟩`, and let `β ∈ [0, 1]` and `μ ∈ (0, 1]`. With
   `σ_ADN = 1 / (m (⟨a⟩ + √⟨a²⟩))` (`adnThreshold`): if `β / μ < σ_ADN`, then for every `α > 1`
   and all initial infected sets `S₀ n`, the probability that the epidemic is eradicated within
   `⌊(ln n)^α⌋` steps tends to `1` as `n → ∞` (quick eradication). If `β / μ > σ_ADN` and
   `μ < 1`, there is `c > 0` such that the probability that the epidemic started with every
   individual infected is eradicated within `⌊e^{c n}⌋` steps tends to `0`, that is, it lasts
   more than `⌊e^{c n}⌋` steps with probability tending to `1` (the epidemic is endemic). For
   `μ = 1` every infected individual recovers at every step, so the start with everyone infected,
   which leaves no one to infect, is eradicated in one step. The two readings of "quickly
   eradicated" and "endemic" are those of Zino and Cao's §2.3 for static networks. The sources do
   not prove this probabilistic form: Perra et al. derive the threshold from a mean-field
   linearization, and Zino and Cao state Theorem 5 citing them. -/
theorem_wanted sis_epidemicThresholds_timeVarying :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (β μ : ℝ), 0 ≤ β → 0 < μ →
      (∀ i j, 0 ≤ A i j) → (∃ c : ℝ, ∀ i j, A i j = c * degree A i * degree A j) →
      0 < ∑ i, degree A i →
      (β / μ < annealedThreshold A →
          IsODELocallyAsymptoticallyStableOn (LevinsNetwork.field (β • A) fun _ => μ)
            (Set.Icc 0 1) 0) ∧
        (annealedThreshold A < β / μ →
          ¬ IsODELyapunovStableOn (LevinsNetwork.field (β • A) fun _ => μ) (Set.Icc 0 1) 0)) ∧
    (∀ (p : ℕ → ℝ) (γ C : ℝ), (∀ k, 0 ≤ p k) → HasSum p 1 → 2 < γ → γ ≤ 3 → 0 < C →
      Tendsto (fun k : ℕ => p k * (k : ℝ) ^ γ) atTop (𝓝 C) →
      Summable (fun k : ℕ => (k : ℝ) * p k) ∧ ¬ Summable (fun k : ℕ => (k : ℝ) ^ 2 * p k) ∧
        Tendsto (fun K : ℕ => (∑ k ∈ range (K + 1), (k : ℝ) * p k) /
          ∑ k ∈ range (K + 1), (k : ℝ) ^ 2 * p k) atTop (𝓝 0)) ∧
    (∀ (n T : ℕ) (G : ℕ → SimpleGraph (Fin n)) (β μ : ℝ), 0 < T → Function.Periodic G T →
      β ∈ Set.Icc (0 : ℝ) 1 → μ ∈ Set.Icc (0 : ℝ) 1 →
      (spectralRadius ℂ ((systemMatrix G β μ T).map (algebraMap ℝ ℂ)) < 1 → ∀ s : ℕ,
          IsLocallyAsymptoticallyStableOn (switchingTrajectory G β μ s T) (Set.Icc 0 1) 0 ∧
            ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ k : ℕ,
              ‖switchingTrajectory G β μ s k x‖ ≤ C * r ^ k * ‖x‖) ∧
        (1 < spectralRadius ℂ ((systemMatrix G β μ T).map (algebraMap ℝ ℂ)) → ∀ s : ℕ,
          ¬ IsLyapunovStableOn (switchingTrajectory G β μ s T) (Set.Icc 0 1) 0)) ∧
    (∀ (m : ℕ) (a : (n : ℕ) → Fin n → ℝ) (a₁ a₂ β μ : ℝ), 1 ≤ m →
      (∀ n i, a n i ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun n : ℕ => (∑ i, a n i) / n) atTop (𝓝 a₁) →
      Tendsto (fun n : ℕ => (∑ i, a n i ^ 2) / n) atTop (𝓝 a₂) → 0 < a₁ →
      β ∈ Set.Icc (0 : ℝ) 1 → μ ∈ Set.Ioc (0 : ℝ) 1 →
      (β / μ < adnThreshold m a₁ a₂ → ∀ α : ℝ, 1 < α → ∀ S₀ : (n : ℕ) → Finset (Fin n),
          Tendsto (fun n : ℕ => eradicationProb m (a n) β μ ⌊Real.log n ^ α⌋₊ (S₀ n)) atTop
            (𝓝 1)) ∧
        (μ < 1 → adnThreshold m a₁ a₂ < β / μ → ∃ c > 0,
          Tendsto (fun n : ℕ => eradicationProb m (a n) β μ ⌊Real.exp (c * n)⌋₊ univ) atTop
            (𝓝 0)))

end WantedExt.Biology.Epidemiology.TimeVaryingSISThresholdsWanted
