/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthMoran
public import Domains.Biology.Ecology.IsothermalTheorem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Basic
import MathlibExt.Analysis.Asymptotics.SecondOrderExpansion
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import MathlibExt.Probability.MarkovChain.AbsorptionExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak-selection fixation under death-Birth updating: the coalescence-time formula

On a connected weighted undirected graph on `N ≥ 2` vertices with symmetric nonnegative weights
`w_ij` and no self-loops, death-Birth updating (`DeathBirthMoran.transitionMatrix`) replaces a
uniformly chosen vertex `v` by the offspring of a vertex `u` chosen with probability proportional
to `w_uv` times the fecundity of `u`: `r` for a mutant and `1` for a resident. A single mutant of
fecundity `r = 1 + δ` placed at a uniformly random vertex fixates with probability
`ρ(1 + δ) = 1/N + δ (N_eff - 2) / (2N) + O(δ²)`. Here `N_eff = ∑_i π_i τ_i` is the effective
population size, `π_i = w_i / ∑_j w_j` the relative weighted degree, `p_ij = w_ij / w_i` the random
walk, `τ_ij` the solution of the coalescence-time equations and `τ_i = 1 + ∑_j p_ij τ_ij` the
remeeting time. The closed form of the complete graph has first-order coefficient
`(N - 2) / (2N)`, so near `r = 1` the graph's fixation probability lies below the complete graph's
for `r < 1` and above it for `r > 1` when `N_eff > N`, and the reverse holds when `N_eff < N`.

## Main definitions

* `vertexWeight`, `transProb`, `statDist`: the weighted degrees `w_i`, the random walk `p_ij` and
  the relative weighted degrees `π_i`.
* `IsCoalescenceTime`, `remeetingTime`, `effectivePopSize`: the coalescence-time equations, the
  remeeting times and the effective population size.
* `completeFixation`: the closed form `((N - 1) / N) (1 - r⁻¹) / (1 - r^{-(N-1)})`.

## Main results

* `statDist_mul_transProb_comm`, `sum_statDist_mul_transProb`: the random walk is reversible, and
  `π` is stationary.
* `exists_pow_transitionMatrix_pos`: for every `r > 0`, from every nonempty mutant set, the
  death-Birth chain is at the all-mutant state after some number of steps with positive probability.
* `fixationProbFrom_one`, `fixationProb_one`: the neutral chain started from `S` fixates with
  probability `∑_{i ∈ S} π_i`, and a uniformly placed neutral mutant with probability `1/N`.
* `isCoalescenceTime_unique`: the coalescence-time equations have at most one solution.
* `sum_statDist_mul_sum_sum_transProb_mul`: `∑_v π_v ∑_i ∑_j p_vi p_vj τ_ij = N_eff - 2`.
* `fixationProb_weakSelection`: the expansion in `δ` and the comparison with the complete graph.

## Implementation notes

The source obtains the first-order coefficient from the stationary distribution of the process
with a small mutation rate (S1 Appendix, Eqs. (8)–(12)). The proof here uses no mutation. The
fixation probabilities `h_r(S)` are the absorption probabilities of the death-Birth chain at the
all-mutant state. Their first-order coefficient `h'` at `r = 1` vanishes at the two absorbing
states and solves the Poisson equations `h' = s + P h'` of the neutral chain `P`. The source
`s(S) = (2N)⁻¹ ∑_i ∑_j c_ij (x_i - x_j)²`, with `c_ij = ∑_v π_v p_vi p_vj` and `x` the indicator
of `S`, is the first-order change in one step of the `π`-weighted mutant frequency. Let `M_ij`
solve the Poisson equations with the source `(x_i - x_j)²` and vanish at the absorbing states,
and let `η_ij` be the average of `M_ij` over the `N` single-mutant states. One neutral step of
`(x_i - x_j)²` shows that `η` solves the coalescence-time equations, so `η = τ` by uniqueness,
and the first-order coefficient of `ρ` is `(2N)⁻¹ ∑_i ∑_j c_ij τ_ij = (N_eff - 2) / (2N)`. For
`r ≠ 1` the closed form `completeFixation N r` equals `((N - 1) / N) (∑_{k < N - 1} r^{-k})⁻¹`,
which has no singularity at `r = 1`.

## References

* B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
  https://doi.org/10.1371/journal.pcbi.1007529: Eq. (8), and S1 Appendix, Sections 1 and 2,
  Eqs. (1), (7), (11), (13), (15)–(17) and (20)–(22).
-/

@[expose] public section

namespace Domains.Biology.Ecology.DeathBirthWeakSelection

open Filter Topology Asymptotics
open Domains.Biology.Ecology.DeathBirthMoran (fixationProb)
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

/-- The **weighted degree** `w_i = ∑_j w_ij` of vertex `i`. -/
def vertexWeight {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j, W i j

/-- The **random-walk transition probabilities** `p_ij = w_ij / w_i`, with `x / 0 = 0`. For
nonnegative weights on a connected graph with `N ≥ 2`, every `w_i > 0` (not proved here). -/
noncomputable def transProb {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  W i j / vertexWeight W i

/-- The **relative weighted degree** `π_i = w_i / ∑_j w_j`. For symmetric nonnegative weights on a
connected graph it is the stationary distribution of the random walk `transProb` (Allen et al.
2020, Methods; not proved here). -/
noncomputable def statDist {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  vertexWeight W i / ∑ j, vertexWeight W j

/-- `τ` solves the **coalescence-time equations**: `τ_ii = 0` for every vertex, and for `i ≠ j`,
`τ_ij = 1 + ½ ∑_k (p_ik τ_jk + p_jk τ_ik)`. On a connected graph with symmetric nonnegative weights
the solution is the expected meeting time of two walkers of which one chosen at random steps at
each time (Allen et al. 2020, Eq. (5); not proved here). -/
def IsCoalescenceTime {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℝ) : Prop :=
  (∀ i, τ i i = 0) ∧
    ∀ i j, i ≠ j →
      τ i j = 1 + (∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) / 2

/-- The **remeeting time** `τ_i = 1 + ∑_j p_ij τ_ij` of vertex `i`. -/
noncomputable def remeetingTime {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  1 + ∑ j, transProb W i j * τ i j

/-- The **effective population size** `N_eff = ∑_i π_i τ_i`. -/
noncomputable def effectivePopSize {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, statDist W i * remeetingTime W τ i

/-- The **complete-graph closed form** `((N - 1) / N) ((1 - r⁻¹) / (1 - r^{-(N-1)}))`, via
`moranFixation`. For `r > 0`, `r ≠ 1` and `N ≥ 2` it is the death-Birth fixation probability
`ρ_{K_N}(r)` on the complete graph (Allen et al. 2020, Eq. (1); not proved here). The definition is
total: at `r = 1` the convention `0 / 0 = 0` gives `0`, not the neutral value `1/N`. -/
noncomputable def completeFixation (N : ℕ) (r : ℝ) : ℝ :=
  ((N : ℝ) - 1) / (N : ℝ) * moranFixation r (N - 1)

open Finset
open Domains.Biology.Ecology.DeathBirthMoran

variable {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}

/-! ### The random walk on the graph -/

section RandomWalk

-- An edge of the graph of a symmetric weight matrix has positive weight.
private theorem pos_of_adj (hsymm : W.IsSymm) {i j : Fin N}
    (h : (SimpleGraph.fromRel fun i j => 0 < W i j).Adj i j) : 0 < W i j := by
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h
  · rwa [hsymm.apply i j] at h

-- Every vertex of a connected graph on `N ≥ 2` vertices has a neighbour.
private theorem exists_pos_weight (hN : 2 ≤ N) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) (i : Fin N) :
    ∃ j, 0 < W i j := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨p⟩ := hconn.preconnected i j
  cases p with
  | nil => exact absurd rfl hj
  | cons h _ => exact ⟨_, pos_of_adj hsymm h⟩

/-- **The weighted degrees of a connected graph are positive.** For a symmetric nonnegative
weight matrix $W$ on $N \ge 2$ vertices whose graph is connected, $w_i = \sum_j w_{ij} > 0$ for
every vertex $i$.

Source: derived here. -/
theorem vertexWeight_pos (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) (i : Fin N) :
    0 < vertexWeight W i := by
  obtain ⟨j, hj⟩ := exists_pos_weight hN hsymm hconn i
  exact sum_pos' (fun k _ => hW i k) ⟨j, mem_univ _, hj⟩

-- For a symmetric weight matrix, the weights into `v` sum to the weighted degree of `v`.
private theorem sum_weight_left (hsymm : W.IsSymm) (v : Fin N) :
    ∑ u, W u v = vertexWeight W v :=
  sum_congr rfl fun u _ => hsymm.apply v u

private theorem transProb_nonneg (hW : ∀ i j, 0 ≤ W i j) (i j : Fin N) : 0 ≤ transProb W i j :=
  div_nonneg (hW i j) (sum_nonneg fun k _ => hW i k)

private theorem sum_transProb {i : Fin N} (hpos : 0 < vertexWeight W i) :
    ∑ j, transProb W i j = 1 := by
  simp only [transProb, ← sum_div]
  exact div_self hpos.ne'

-- The total weight `∑_j w_j` is positive.
private theorem sum_vertexWeight_pos [Nonempty (Fin N)] (hpos : ∀ i, 0 < vertexWeight W i) :
    0 < ∑ j, vertexWeight W j :=
  sum_pos (fun j _ => hpos j) univ_nonempty

private theorem statDist_pos [Nonempty (Fin N)] (hpos : ∀ i, 0 < vertexWeight W i) (i : Fin N) :
    0 < statDist W i :=
  div_pos (hpos i) (sum_vertexWeight_pos hpos)

private theorem sum_statDist [Nonempty (Fin N)] (hpos : ∀ i, 0 < vertexWeight W i) :
    ∑ i, statDist W i = 1 := by
  simp only [statDist, ← sum_div]
  exact div_self (sum_vertexWeight_pos hpos).ne'

-- `π_i p_ij = w_ij / ∑_k w_k`.
private theorem statDist_mul_transProb (hpos : ∀ i, 0 < vertexWeight W i) (i j : Fin N) :
    statDist W i * transProb W i j = W i j / ∑ k, vertexWeight W k := by
  have := (hpos i).ne'
  simp only [statDist, transProb]
  field_simp

/-- **Reversibility of the random walk.** For a symmetric weight matrix with positive weighted
degrees, the random walk $p_{ij} = w_{ij} / w_i$ is reversible with respect to
$\pi_i = w_i / \sum_k w_k$: $\pi_i p_{ij} = \pi_j p_{ji}$.

Source: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Eq. (1) with $n = 1$
(not read; unverified). -/
theorem statDist_mul_transProb_comm (hsymm : W.IsSymm) (hpos : ∀ i, 0 < vertexWeight W i)
    (i j : Fin N) : statDist W i * transProb W i j = statDist W j * transProb W j i := by
  rw [statDist_mul_transProb hpos, statDist_mul_transProb hpos, hsymm.apply i j]

/-- **Stationarity of the relative weighted degrees.** For a symmetric weight matrix with positive
weighted degrees, $\pi_i = w_i / \sum_k w_k$ is stationary for the random walk
$p_{ij} = w_{ij} / w_i$: $\sum_i \pi_i p_{ij} = \pi_j$.

Source: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Section 1.2. -/
theorem sum_statDist_mul_transProb (hsymm : W.IsSymm) (hpos : ∀ i, 0 < vertexWeight W i)
    (j : Fin N) : ∑ i, statDist W i * transProb W i j = statDist W j := by
  simp only [statDist_mul_transProb hpos]
  rw [← sum_div, sum_weight_left hsymm]
  rfl

end RandomWalk

/-! ### Absorption of the death-Birth chain -/

section Absorption

-- The vertex `v` has an in-neighbour.
private theorem exists_pos_weight_left (hN : 2 ≤ N) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) (v : Fin N) :
    ∃ u, 0 < W u v := by
  obtain ⟨u, hu⟩ := exists_pos_weight hN hsymm hconn v
  exact ⟨u, by rwa [← hsymm.apply u v]⟩

-- If `u ∈ S` has a neighbour `v`, the chain moves from `S` to `S ∪ {v}` with positive
-- probability.
private theorem transitionMatrix_insert_pos (hW : ∀ i j, 0 ≤ W i j)
    (hin : ∀ v, ∃ u, 0 < W u v) {r : ℝ} (hr : 0 < r) {S : Finset (Fin N)} {u v : Fin N}
    (hu : u ∈ S) (huv : 0 < W u v) : 0 < transitionMatrix W r S (insert v S) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin N) := by
    have : 0 < Fintype.card (Fin N) := Fintype.card_pos_iff.2 ⟨u⟩
    exact_mod_cast this
  have hterm : ∀ v' u', 0 ≤ W u' v' * fitness r S u' / (∑ u'', W u'' v' * fitness r S u'') *
      (if replace S u' v' = insert v S then 1 else 0) := fun v' u' =>
    mul_nonneg (div_nonneg (mul_nonneg (hW u' v') (fitness_pos hr S u').le)
      (sum_nonneg fun u'' _ => mul_nonneg (hW u'' v') (fitness_pos hr S u'').le))
      (by split_ifs <;> norm_num)
  simp only [transitionMatrix, Matrix.of_apply]
  refine mul_pos (inv_pos.2 hcard) (sum_pos' (fun v' _ => sum_nonneg fun u' _ => hterm v' u')
    ⟨v, mem_univ _, sum_pos' (fun u' _ => hterm v u') ⟨u, mem_univ _, ?_⟩⟩)
  have hrep : replace S u v = insert v S := by simp [replace, hu]
  simp only [hrep, ite_true, mul_one]
  exact div_pos (mul_pos huv (fitness_pos hr S u)) (sum_mul_fitness_pos hW hr (hin v) S)

/-- **The death-Birth chain reaches fixation from every nonempty state.** For a symmetric
nonnegative weight matrix on $N \ge 2$ vertices whose graph is connected and every fitness
$r > 0$, the chain started at any nonempty mutant set $S$ is at the all-mutant state $V$ after some
number $n$ of steps with positive probability: $P^n(S, V) > 0$, where $P$ is the death-Birth
transition matrix with mutant fitness $r$.

Source: derived here. -/
theorem exists_pow_transitionMatrix_pos (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {r : ℝ} (hr : 0 < r)
    {S : Finset (Fin N)} (hS : S.Nonempty) : ∃ n, 0 < (transitionMatrix W r ^ n) S univ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hin := exists_pos_weight_left hN hsymm hconn
  have hP := transitionMatrix_mem_rowStochastic hW hr hin
  -- induction on the number of residents
  suffices h : ∀ k, ∀ S : Finset (Fin N), S.Nonempty → (univ \ S).card = k →
      ∃ n, 0 < (transitionMatrix W r ^ n) S univ from h _ S hS rfl
  intro k
  induction k with
  | zero =>
    intro S _ hk
    have hSu : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
      exact eq_univ_of_forall fun x => hk (mem_univ x)
    exact ⟨0, by simp [hSu]⟩
  | succ k ih =>
    intro S hSne hk
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∉ S := by
      by_contra! h
      have : univ \ S = ∅ := sdiff_eq_empty_iff_subset.2 fun x _ => h x
      rw [this, card_empty] at hk
      omega
    -- a boundary edge `u ∈ S`, `v ∉ S`
    obtain ⟨p⟩ := hconn.preconnected u₀ v₀
    obtain ⟨d, -, hdS, hdS'⟩ := p.exists_boundary_dart (S : Set (Fin N)) hu₀ hv₀
    have hpos := transitionMatrix_insert_pos hW hin hr (S := S) hdS (pos_of_adj hsymm d.adj)
    have hk' : (univ \ insert d.snd S).card = k := by
      have hmem : d.snd ∈ univ \ S := mem_sdiff.2 ⟨mem_univ _, hdS'⟩
      rw [sdiff_insert, card_erase_of_mem hmem, hk]
      rfl
    obtain ⟨n, hn⟩ := ih (insert d.snd S) (insert_nonempty _ _) hk'
    refine ⟨n + 1, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    calc 0 < transitionMatrix W r S (insert d.snd S) *
          (transitionMatrix W r ^ n) (insert d.snd S) univ := mul_pos hpos hn
      _ ≤ ∑ T, transitionMatrix W r S T * (transitionMatrix W r ^ n) T univ :=
          single_le_sum (f := fun T => transitionMatrix W r S T * (transitionMatrix W r ^ n) T univ)
            (fun T _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
              (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))) (mem_univ _)

-- The empty state is absorbing.
private theorem transitionMatrix_empty_empty [Nonempty (Fin N)] (hW : ∀ i j, 0 ≤ W i j)
    {r : ℝ} (hr : 0 < r) (hin : ∀ v, ∃ u, 0 < W u v) : transitionMatrix W r ∅ ∅ = 1 := by
  have h := sum_transitionMatrix_mul_of_forall hW hr hin ∅
    (g := fun T => if T = ∅ then 1 else 0) (c := 1) fun u v => by simp [replace_empty]
  simpa using h

-- The hypotheses of the absorption results for the death-Birth chain, with the absorbing
-- states `∅` and `V`.
private theorem absorption_hyp (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {r : ℝ} (hr : 0 < r) :
    transitionMatrix W r ∈ Matrix.rowStochastic ℝ (Finset (Fin N)) ∧
      (∀ b ∈ ({∅, univ} : Set (Finset (Fin N))), transitionMatrix W r b b = 1) ∧
      ∀ S ∉ ({∅, univ} : Set (Finset (Fin N))),
        ∃ n, ∃ b ∈ ({∅, univ} : Set (Finset (Fin N))), 0 < (transitionMatrix W r ^ n) S b := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hin := exists_pos_weight_left hN hsymm hconn
  refine ⟨transitionMatrix_mem_rowStochastic hW hr hin, fun b hb => ?_, fun S hS => ?_⟩
  · rcases hb with rfl | rfl
    · exact transitionMatrix_empty_empty hW hr hin
    · exact transitionMatrix_univ_univ hW hr hin
  · have hne : S.Nonempty := nonempty_iff_ne_empty.2 fun h => hS (Or.inl h)
    obtain ⟨n, hn⟩ := exists_pow_transitionMatrix_pos hN hW hsymm hconn hr hne
    exact ⟨n, univ, Or.inr rfl, hn⟩

end Absorption

/-! ### The neutral chain -/

section Neutral

-- The type of vertex `i` in the state `S`: `1` for a mutant, `0` for a resident.
private def ind (S : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ S then 1 else 0

private theorem ind_replace (S : Finset (Fin N)) (u v i : Fin N) :
    ind (replace S u v) i = if i = v then ind S u else ind S i := by
  unfold ind replace
  by_cases hu : u ∈ S <;> by_cases hi : i = v <;> simp [hu, hi]

-- The `π`-weighted mutant frequency `∑_{i ∈ S} π_i`.
private noncomputable def phi (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i, statDist W i * ind S i

private theorem phi_replace (S : Finset (Fin N)) (u v : Fin N) :
    phi W (replace S u v) = phi W S + statDist W v * (ind S u - ind S v) := by
  simp only [phi, ind_replace]
  have : ∀ i, statDist W i * (if i = v then ind S u else ind S i) =
      statDist W i * ind S i + if i = v then statDist W i * (ind S u - ind S i) else 0 := by
    intro i
    split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

-- One step of the neutral chain: `∑_T P(S, T) g(T) = N⁻¹ ∑_v ∑_u p_vu g(replace S u v)`.
private theorem sum_transitionMatrix_one_mul (hsymm : W.IsSymm)
    (S : Finset (Fin N)) (g : Finset (Fin N) → ℝ) :
    ∑ T, transitionMatrix W 1 S T * g T =
      (N : ℝ)⁻¹ * ∑ v, ∑ u, transProb W v u * g (replace S u v) := by
  rw [sum_transitionMatrix_mul, Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  have hf : ∀ u', fitness 1 S u' = 1 := fun u' => by simp [fitness]
  simp only [hf, mul_one, sum_weight_left hsymm, transProb, hsymm.apply v u]

private theorem phi_harmonic (hsymm : W.IsSymm) (hpos : ∀ i, 0 < vertexWeight W i)
    (S : Finset (Fin N)) : ∑ T, transitionMatrix W 1 S T * phi W T = phi W S := by
  rw [sum_transitionMatrix_one_mul hsymm]
  simp only [phi_replace, mul_add, sum_add_distrib, ← sum_mul]
  simp only [sum_transProb (hpos _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the drift `∑_v π_v ∑_u p_vu (x_u - x_v)` vanishes by stationarity
  have hdrift : ∑ v, ∑ u, transProb W v u * (statDist W v * (ind S u - ind S v)) = 0 := by
    have h1 : ∀ v, ∑ u, transProb W v u * (statDist W v * (ind S u - ind S v)) =
        ∑ u, statDist W v * transProb W v u * ind S u - statDist W v * ind S v := by
      intro v
      have : ∑ u, transProb W v u * (statDist W v * (ind S u - ind S v)) =
          ∑ u, statDist W v * transProb W v u * ind S u -
            statDist W v * ind S v * ∑ u, transProb W v u := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [this, sum_transProb (hpos v), mul_one]
    simp only [h1, sum_sub_distrib]
    rw [sum_comm]
    simp only [← sum_mul, sum_statDist_mul_transProb hsymm hpos]
    ring
  rw [hdrift, mul_zero, add_zero, mul_one]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [phi]
  · field_simp

/-- **Neutral fixation probabilities under death-Birth updating.** For a symmetric nonnegative
weight matrix on $N \ge 2$ vertices with a connected graph, the neutral ($r = 1$) death-Birth chain
started from the mutant set $S$ fixates with probability $\sum_{i \in S} \pi_i$, where
$\pi_i = w_i / \sum_j w_j$ and $w_i = \sum_j w_{ij}$.

Source: derived here. B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela,
J. Kolodny, D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and
reducers of fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Section 2.1 (not read; unverified),
give $N \pi_i$ as the
reproductive value of vertex $i$. -/
theorem fixationProbFrom_one (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) (S : Finset (Fin N)) :
    fixationProbFrom W 1 S = ∑ i ∈ S, statDist W i := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpos := vertexWeight_pos hN hW hsymm hconn
  obtain ⟨hP, habs, hB⟩ := absorption_hyp hN hW hsymm hconn one_pos
  have hphi : ∀ T, phi W T = ∑ i ∈ T, statDist W i := fun T => by
    simp only [phi, ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [← hphi]
  refine Matrix.limUnder_pow_apply_eq_of_harmonic hP habs hB (z := univ) (Or.inr rfl)
    (fun x _ => (phi_harmonic hsymm hpos x).symm) ?_ ?_ S
  · rw [hphi, sum_statDist hpos]
  · rintro b (rfl | rfl) hb
    · simp [phi, ind]
    · exact absurd rfl hb

/-- **Neutral fixation probability of a single mutant under death-Birth updating.** For a
symmetric nonnegative weight matrix on $N \ge 2$ vertices with a connected graph, a neutral mutant
placed at a uniformly random vertex fixates with probability $1/N$.

Source: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Section 2.2. -/
theorem fixationProb_one (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    fixationProb W 1 = 1 / N := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpos := vertexWeight_pos hN hW hsymm hconn
  simp only [fixationProb, fixationProbFrom_one hN hW hsymm hconn, sum_singleton,
    sum_statDist hpos, Fintype.card_fin]

end Neutral

/-! ### The first-order coefficient of the transition matrix -/

section Derivative

-- The derivative at `r = 1` of the probability `w_uv f(u) / ∑_{u'} w_u'v f(u')` that `u` places a
-- copy of itself on `v`: `p_vu (x_u - a_v)`, where `a_v = ∑_{u'} p_vu' x_u'` is the mutant
-- frequency among the neighbours of `v`.
private noncomputable def rateDeriv (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N))
    (u v : Fin N) : ℝ :=
  transProb W v u * (ind S u - ∑ u', transProb W v u' * ind S u')

-- The derivative of the transition matrix at `r = 1`.
private noncomputable def transitionDeriv (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  Matrix.of fun S T =>
    (N : ℝ)⁻¹ * ∑ v, ∑ u, rateDeriv W S u v * if replace S u v = T then 1 else 0

-- The second-order expansion of the transition matrix at `r = 1`.
private theorem isBigO_transitionMatrix_sub_sub (hsymm : W.IsSymm)
    (hpos : ∀ i, 0 < vertexWeight W i) (S T : Finset (Fin N)) :
    (fun t => transitionMatrix W t S T - transitionMatrix W 1 S T -
      (t - 1) * transitionDeriv W S T) =O[𝓝 1] fun t => (t - 1) ^ 2 := by
  have e1 : ∀ v u, transProb W v u = W u v / vertexWeight W v := fun v u => by
    rw [transProb, hsymm.apply u v]
  have e2 : ∀ v, ∑ u', transProb W v u' * ind S u' =
      (∑ u', W u' v * ind S u') / vertexWeight W v := fun v => by
    rw [sum_div]
    exact sum_congr rfl fun u' _ => by rw [e1]; ring
  -- each probability `w_uv f(u) / ∑_{u'} w_u'v f(u')`
  have hterm : ∀ v u, (fun t => W u v * fitness t S u / (∑ u', W u' v * fitness t S u') -
      transProb W v u - (t - 1) * rateDeriv W S u v) =O[𝓝 1] fun t => (t - 1) ^ 2 := by
    intro v u
    have hnum : (fun t => W u v * fitness t S u - W u v - (t - 1) * (W u v * ind S u)) =O[𝓝 1]
        fun t => (t - 1) ^ 2 := by
      refine (isBigO_zero (fun t : ℝ => (t - 1) ^ 2) (𝓝 1)).congr_left fun t => ?_
      simp only [fitness, ind]
      split_ifs <;> ring
    have hden : (fun t => (∑ u', W u' v * fitness t S u') - vertexWeight W v -
        (t - 1) * ∑ u', W u' v * ind S u') =O[𝓝 1] fun t => (t - 1) ^ 2 := by
      refine (isBigO_zero (fun t : ℝ => (t - 1) ^ 2) (𝓝 1)).congr_left fun t => ?_
      rw [← sum_weight_left hsymm, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine (sum_eq_zero fun u' _ => ?_).symm
      simp only [fitness, ind]
      split_ifs <;> ring
    have hprod := isBigO_mul_sub_sub_sq hnum (isBigO_inv_sub_sub_sq hden (hpos v).ne')
    refine hprod.congr_left fun t => ?_
    have hv := (hpos v).ne'
    simp only [rateDeriv]
    rw [e2, e1]
    simp only [div_eq_mul_inv]
    field_simp
    ring
  -- the transition matrix at `r = 1`
  have hone : ∀ v u, W u v * fitness 1 S u / (∑ u', W u' v * fitness 1 S u') = transProb W v u :=
    fun v u => by
      have hf : ∀ u', fitness 1 S u' = 1 := fun u' => by simp [fitness]
      simp only [hf, mul_one, sum_weight_left hsymm, e1]
  set c : Fin N → Fin N → ℝ := fun u v => if replace S u v = T then 1 else 0 with hc
  have hinner : ∀ v, (fun t =>
      ∑ u, W u v * fitness t S u / (∑ u', W u' v * fitness t S u') * c u v -
        ∑ u, transProb W v u * c u v - (t - 1) * ∑ u, rateDeriv W S u v * c u v) =O[𝓝 1]
      fun t => (t - 1) ^ 2 := fun v =>
    isBigO_sum_sub_sub_sq univ
      (f := fun u t => W u v * fitness t S u / (∑ u', W u' v * fitness t S u') * c u v)
      (a := fun u => transProb W v u * c u v) (b := fun u => rateDeriv W S u v * c u v)
      fun u _ => ((hterm v u).const_mul_left (c u v)).congr_left fun t => by ring
  have hsum := isBigO_sum_sub_sub_sq univ
    (f := fun v t => ∑ u, W u v * fitness t S u / (∑ u', W u' v * fitness t S u') * c u v)
    (a := fun v => ∑ u, transProb W v u * c u v) (b := fun v => ∑ u, rateDeriv W S u v * c u v)
    fun v _ => hinner v
  refine ((hsum.const_mul_left (N : ℝ)⁻¹)).congr_left fun t => ?_
  simp only [transitionMatrix, transitionDeriv, Matrix.of_apply, Fintype.card_fin, hone, hc]
  simp only [mul_sub, mul_sum]
  ring_nf

-- One step of the derivative: `∑_T P'(S, T) g(T) = N⁻¹ ∑_v ∑_u p_vu (x_u - a_v) g(replace S u v)`.
private theorem sum_transitionDeriv_mul (S : Finset (Fin N)) (g : Finset (Fin N) → ℝ) :
    ∑ T, transitionDeriv W S T * g T =
      (N : ℝ)⁻¹ * ∑ v, ∑ u, rateDeriv W S u v * g (replace S u v) := by
  simp only [transitionDeriv, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, mul_assoc]

private theorem ind_mul_self (S : Finset (Fin N)) (i : Fin N) : ind S i * ind S i = ind S i := by
  unfold ind
  split_ifs <;> norm_num

-- The indicator `(x_i - x_j)²` that the vertices `i` and `j` carry different types.
private def pairDiff (S : Finset (Fin N)) (i j : Fin N) : ℝ := (ind S i - ind S j) ^ 2

-- The weight `c_ij = ∑_v π_v p_vi p_vj` with which the two ends of a two-step walk through a
-- stationary vertex compete.
private noncomputable def pairWeight (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  ∑ v, statDist W v * transProb W v i * transProb W v j

-- For a probability vector `p` and a `0`-`1` vector `x` with mean `a = ∑_u p_u x_u`,
-- `∑_i ∑_j p_i p_j (x_i - x_j)² = 2 (a - a²)`.
private theorem sum_sum_mul_pairDiff {p : Fin N → ℝ} (hp : ∑ u, p u = 1) (S : Finset (Fin N)) :
    ∑ i, ∑ j, p i * p j * pairDiff S i j =
      2 * ((∑ u, p u * ind S u) - (∑ u, p u * ind S u) ^ 2) := by
  have hsq : ∀ u, p u * ind S u ^ 2 = p u * ind S u := fun u => by rw [sq, ind_mul_self]
  have h : ∀ i j, p i * p j * pairDiff S i j =
      p j * (p i * ind S i ^ 2) - 2 * ((p i * ind S i) * (p j * ind S j)) +
        p i * (p j * ind S j ^ 2) := fun i j => by
    simp only [pairDiff]
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hsq, hp]
  ring

-- The drift: `∑_T P'(S, T) φ(T) = (2N)⁻¹ ∑_i ∑_j c_ij (x_i - x_j)²`.
private theorem sum_transitionDeriv_mul_phi (hsymm : W.IsSymm)
    (hpos : ∀ i, 0 < vertexWeight W i) (S : Finset (Fin N)) :
    ∑ T, transitionDeriv W S T * phi W T =
      (2 * N : ℝ)⁻¹ * ∑ i, ∑ j, pairWeight W i j * pairDiff S i j := by
  rw [sum_transitionDeriv_mul]
  -- for each `v`, `∑_u p_vu (x_u - a_v) φ(replace S u v) = π_v (a_v - a_v²)`
  have hv : ∀ v, ∑ u, rateDeriv W S u v * phi W (replace S u v) =
      statDist W v * ((∑ u, transProb W v u * ind S u) - (∑ u, transProb W v u * ind S u) ^ 2) := by
    intro v
    set a := ∑ u, transProb W v u * ind S u with ha
    have hp := sum_transProb (hpos v)
    have h : ∀ u, rateDeriv W S u v * phi W (replace S u v) =
        phi W S * (transProb W v u * ind S u) - phi W S * a * transProb W v u +
          statDist W v * (transProb W v u * ind S u * ind S u) -
          statDist W v * a * (transProb W v u * ind S u) -
          statDist W v * ind S v * (transProb W v u * ind S u) +
          statDist W v * ind S v * a * transProb W v u := fun u => by
      simp only [rateDeriv, phi_replace, ← ha]
      ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_assoc, ind_mul_self, ← ha, hp]
    ring
  simp only [hv]
  -- the pair form
  have hpair : ∑ i, ∑ j, pairWeight W i j * pairDiff S i j =
      ∑ v, statDist W v * ∑ i, ∑ j, transProb W v i * transProb W v j * pairDiff S i j := by
    simp only [pairWeight, sum_mul, mul_sum]
    calc ∑ i, ∑ j, ∑ v, statDist W v * transProb W v i * transProb W v j * pairDiff S i j
        = ∑ i, ∑ v, ∑ j, statDist W v * transProb W v i * transProb W v j * pairDiff S i j :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ v, ∑ i, ∑ j, statDist W v * transProb W v i * transProb W v j * pairDiff S i j :=
          sum_comm
      _ = _ := sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          ring
  rw [hpair]
  simp only [sum_sum_mul_pairDiff (sum_transProb (hpos _))]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact Fin.elim0 v
  · field_simp

-- One neutral step of `(x_i - x_j)²`, for `i ≠ j`: the vacancy is at `i` with probability `1/N`,
-- when `x_i` becomes `x_k` with probability `p_ik`, at `j` with probability `1/N`, and elsewhere
-- with probability `(N - 2)/N`, when nothing changes.
private theorem sum_transitionMatrix_one_mul_pairDiff (hsymm : W.IsSymm)
    (hpos : ∀ i, 0 < vertexWeight W i) {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N)) :
    ∑ T, transitionMatrix W 1 S T * pairDiff T i j = (N : ℝ)⁻¹ * (((N : ℝ) - 2) * pairDiff S i j +
      ∑ k, (transProb W i k * pairDiff S k j + transProb W j k * pairDiff S i k)) := by
  rw [sum_transitionMatrix_one_mul hsymm]
  congr 1
  have hv : ∀ v, ∑ u, transProb W v u * pairDiff (replace S u v) i j = pairDiff S i j +
      (if v = i then (∑ k, transProb W i k * pairDiff S k j) - pairDiff S i j else 0) +
      (if v = j then (∑ k, transProb W j k * pairDiff S i k) - pairDiff S i j else 0) := by
    intro v
    simp only [pairDiff, ind_replace]
    by_cases hvi : v = i
    · subst hvi
      simp only [ite_true, hij, Ne.symm hij, ite_false, add_zero]
      ring
    · by_cases hvj : v = j
      · subst hvj
        simp only [ite_true, hij, hvi, ite_false, add_zero]
        ring
      · simp only [Ne.symm hvi, Ne.symm hvj, hvi, hvj, ite_false, add_zero]
        rw [← sum_mul, sum_transProb (hpos v), one_mul]
  simp only [hv, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Derivative

/-! ### Coalescence times -/

section Coalescence

-- A solution of the coalescence equations is symmetric.
private theorem isCoalescenceTime_symm {τ : Fin N → Fin N → ℝ} (hτ : IsCoalescenceTime W τ)
    (i j : Fin N) : τ i j = τ j i := by
  by_cases hij : i = j
  · rw [hij]
  · rw [hτ.2 i j hij, hτ.2 j i (Ne.symm hij)]
    congr 2
    exact sum_congr rfl fun k _ => add_comm _ _

-- The maximum principle: one solution of the coalescence equations lies below another.
private theorem le_of_isCoalescenceTime (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {τ τ' : Fin N → Fin N → ℝ}
    (hτ : IsCoalescenceTime W τ) (hτ' : IsCoalescenceTime W τ') (i j : Fin N) :
    τ i j ≤ τ' i j := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpos := vertexWeight_pos hN hW hsymm hconn
  set d : Fin N → Fin N → ℝ := fun i j => τ i j - τ' i j with hd
  have hdsymm : ∀ a b, d a b = d b a := fun a b => by
    simp only [hd, isCoalescenceTime_symm hτ a b, isCoalescenceTime_symm hτ' a b]
  have hdiag : ∀ a, d a a = 0 := fun a => by simp [hd, hτ.1 a, hτ'.1 a]
  have hrec : ∀ a b, a ≠ b →
      d a b = (∑ k, (transProb W a k * d b k + transProb W b k * d a k)) / 2 := by
    intro a b hab
    simp only [hd]
    rw [hτ.2 a b hab, hτ'.2 a b hab]
    simp only [mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  -- the maximum `M` of `d`
  obtain ⟨⟨i₀, j₀⟩, -, hmax⟩ := exists_max_image (univ : Finset (Fin N × Fin N))
    (fun q => d q.1 q.2) univ_nonempty
  set M := d i₀ j₀ with hM
  have hle : ∀ a b, d a b ≤ M := fun a b => hmax (a, b) (mem_univ _)
  -- the maximum spreads to the neighbours of the first vertex of a pair of distinct vertices
  have hprop : ∀ a b, d a b = M → a ≠ b → ∀ k, 0 < W a k → d k b = M := by
    intro a b hab hne k hk
    have hr := hrec a b hne
    have hnn : ∀ k ∈ univ,
        0 ≤ transProb W a k * (M - d b k) + transProb W b k * (M - d a k) := fun k _ =>
      add_nonneg (mul_nonneg (transProb_nonneg hW a k) (sub_nonneg.2 (hle b k)))
        (mul_nonneg (transProb_nonneg hW b k) (sub_nonneg.2 (hle a k)))
    have hsum0 : ∑ k, (transProb W a k * (M - d b k) + transProb W b k * (M - d a k)) = 0 := by
      have h : ∑ k, (transProb W a k * (M - d b k) + transProb W b k * (M - d a k)) =
          (∑ k, transProb W a k) * M + (∑ k, transProb W b k) * M -
            ∑ k, (transProb W a k * d b k + transProb W b k * d a k) := by
        simp only [mul_sub, sum_add_distrib, sum_sub_distrib, sum_mul]
        ring
      rw [h, sum_transProb (hpos a), sum_transProb (hpos b)]
      linarith
    have hk0 := (sum_eq_zero_iff_of_nonneg hnn).1 hsum0 k (mem_univ k)
    have h1 : transProb W a k * (M - d b k) = 0 := by
      have := mul_nonneg (transProb_nonneg hW b k) (sub_nonneg.2 (hle a k))
      have := mul_nonneg (transProb_nonneg hW a k) (sub_nonneg.2 (hle b k))
      linarith
    have hp : 0 < transProb W a k := div_pos hk (hpos a)
    have h2 : M - d b k = 0 := (mul_eq_zero.1 h1).resolve_left hp.ne'
    rw [hdsymm k b]
    linarith
  -- following a walk to `j₀`, the maximum reaches the diagonal
  have hwalk : ∀ a b (q : (SimpleGraph.fromRel fun i j => 0 < W i j).Walk a b),
      d a b = M → d b b = M := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z h q ih =>
      intro hxz
      by_cases hxz' : x = z
      · rw [hxz'] at hxz
        exact hxz
      · exact ih (hprop x z hxz hxz' y (pos_of_adj hsymm h))
  obtain ⟨p⟩ := hconn.preconnected i₀ j₀
  have hM0 : M = 0 := by rw [← hwalk i₀ j₀ p rfl, hdiag]
  have := hle i j
  simp only [hd] at this
  linarith

/-- **Uniqueness of coalescence times.** For a symmetric nonnegative weight matrix on $N \ge 2$
vertices whose graph is connected, the coalescence-time equations ($\tau_{ii} = 0$, and
$\tau_{ij} = 1 + \tfrac12 \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$ for $i \ne j$, with
$p_{ij} = w_{ij} / w_i$) have at most one solution: two solutions $\tau$, $\tau'$ are equal.

Source: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Eq. (11), where the coalescence times are
called the unique solution of these equations; derived here. -/
theorem isCoalescenceTime_unique (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {τ τ' : Fin N → Fin N → ℝ}
    (hτ : IsCoalescenceTime W τ) (hτ' : IsCoalescenceTime W τ') : τ = τ' :=
  funext fun i => funext fun j => le_antisymm (le_of_isCoalescenceTime hN hW hsymm hconn hτ hτ' i j)
    (le_of_isCoalescenceTime hN hW hsymm hconn hτ' hτ i j)

/-- **The coalescence times at the two ends of a two-step walk.** For a symmetric nonnegative
weight matrix on $N \ge 2$ vertices with no self-loops and a connected graph, and a solution
$\tau$ of the coalescence-time equations,
$\sum_v \pi_v \sum_i \sum_j p_{vi} p_{vj} \tau_{ij} = N_{\mathrm{eff}} - 2$, where
$p_{ij} = w_{ij} / w_i$, $\pi_i = w_i / \sum_j w_j$ and $N_{\mathrm{eff}} = \sum_i \pi_i \tau_i$
with
the remeeting times $\tau_i = 1 + \sum_j p_{ij} \tau_{ij}$.

Source: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner and Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
https://doi.org/10.1371/journal.pcbi.1007529, S1 Appendix, Eq. (20), where the left side is written
$\tau^{(2)} = \sum_i \sum_j \pi_i p^{(2)}_{ij} \tau_{ij}$ (Eq. (13), with $p^{(2)}$ the two-step
walk). -/
theorem sum_statDist_mul_sum_sum_transProb_mul (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm) (hloop : ∀ i, W i i = 0)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {τ : Fin N → Fin N → ℝ}
    (hτ : IsCoalescenceTime W τ) :
    ∑ v, statDist W v * ∑ i, ∑ j, transProb W v i * transProb W v j * τ i j =
      effectivePopSize W τ - 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpos := vertexWeight_pos hN hW hsymm hconn
  set C := ∑ v, statDist W v * ∑ i, ∑ j, transProb W v i * transProb W v j * τ i j with hC
  set T1 := ∑ i, ∑ j, statDist W i * transProb W i j * τ i j with hT1
  have hNeff : effectivePopSize W τ = 1 + T1 := by
    simp only [effectivePopSize, remeetingTime, mul_add, mul_one, sum_add_distrib,
      sum_statDist hpos, mul_sum, hT1, mul_assoc]
  -- the coalescence equations, weighted by `π_i p_ij`; the diagonal terms vanish as `p_ii = 0`
  have hpt : ∀ i j, statDist W i * transProb W i j * (2 * τ i j) = statDist W i * transProb W i j *
      (2 + ∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [transProb, hloop]
    · rw [hτ.2 i j hij]
      ring
  have hsumL : ∑ i, ∑ j, statDist W i * transProb W i j * (2 * τ i j) = 2 * T1 := by
    simp only [hT1, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 : ∑ i, ∑ j, statDist W i * transProb W i j * 2 = 2 := by
    calc ∑ i, ∑ j, statDist W i * transProb W i j * 2 = ∑ i, statDist W i * 2 :=
          sum_congr rfl fun i _ => by rw [← sum_mul, ← mul_sum, sum_transProb (hpos i), mul_one]
      _ = 2 := by rw [← sum_mul, sum_statDist hpos, one_mul]
  have h2 : ∑ i, ∑ j, statDist W i * transProb W i j * ∑ k, transProb W i k * τ j k = C := by
    simp only [hC, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have h3 : ∑ i, ∑ j, statDist W i * transProb W i j * ∑ k, transProb W j k * τ i k = C := by
    rw [show ∑ i, ∑ j, statDist W i * transProb W i j * ∑ k, transProb W j k * τ i k =
        ∑ i, ∑ j, statDist W j * transProb W j i * ∑ k, transProb W j k * τ i k from
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [statDist_mul_transProb_comm hsymm hpos i j]]
    rw [sum_comm]
    simp only [hC, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hsumR : ∑ i, ∑ j, statDist W i * transProb W i j *
      (2 + ∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) = 2 + 2 * C := by
    simp only [sum_add_distrib, mul_add, h1, h2, h3]
    ring
  have key := hsumL.symm.trans
    ((sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpt i j).trans hsumR)
  rw [hNeff]
  linarith

end Coalescence

/-! ### The weak-selection expansion -/

section Expansion

-- `M` solves the Poisson equations `M = s + P M` outside `B` and vanishes on `B`.
private def IsPoisson {X : Type*} [Fintype X] (P : Matrix X X ℝ) (B : Set X) (s M : X → ℝ) :
    Prop :=
  (∀ x ∉ B, M x = s x + ∑ y, P x y * M y) ∧ ∀ b ∈ B, M b = 0

private theorem IsPoisson.add {X : Type*} [Fintype X] {P : Matrix X X ℝ} {B : Set X}
    {s s' M M' : X → ℝ} (h : IsPoisson P B s M) (h' : IsPoisson P B s' M') :
    IsPoisson P B (fun x => s x + s' x) (fun x => M x + M' x) := by
  refine ⟨fun x hx => ?_, fun b hb => by simp only [h.2 b hb, h'.2 b hb, add_zero]⟩
  simp only [mul_add, sum_add_distrib]
  rw [h.1 x hx, h'.1 x hx]
  ring

private theorem IsPoisson.const_mul {X : Type*} [Fintype X] {P : Matrix X X ℝ} {B : Set X}
    {s M : X → ℝ} (h : IsPoisson P B s M) (c : ℝ) :
    IsPoisson P B (fun x => c * s x) (fun x => c * M x) := by
  refine ⟨fun x hx => ?_, fun b hb => by simp only [h.2 b hb, mul_zero]⟩
  change c * M x = c * s x + ∑ y, P x y * (c * M y)
  rw [h.1 x hx, mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun y _ => by ring

private theorem IsPoisson.sum {X ι : Type*} [Fintype X] {P : Matrix X X ℝ} {B : Set X}
    (t : Finset ι) {s M : ι → X → ℝ} (h : ∀ a ∈ t, IsPoisson P B (s a) (M a)) :
    IsPoisson P B (fun x => ∑ a ∈ t, s a x) (fun x => ∑ a ∈ t, M a x) := by
  refine ⟨fun x hx => ?_, fun b hb => sum_eq_zero fun a ha => (h a ha).2 b hb⟩
  have : ∑ y, P x y * ∑ a ∈ t, M a y = ∑ a ∈ t, ∑ y, P x y * M a y := by
    simp only [mul_sum]
    exact sum_comm
  rw [this, ← sum_add_distrib]
  exact sum_congr rfl fun a ha => (h a ha).1 x hx

private theorem phi_eq_sum (T : Finset (Fin N)) : phi W T = ∑ i ∈ T, statDist W i := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

private theorem pairDiff_comm (S : Finset (Fin N)) (i j : Fin N) :
    pairDiff S i j = pairDiff S j i := by
  simp only [pairDiff]
  ring

private theorem pairDiff_self (S : Finset (Fin N)) (i : Fin N) : pairDiff S i i = 0 := by
  simp [pairDiff]

private theorem pairDiff_of_mem_absorbing {S : Finset (Fin N)}
    (hS : S ∈ ({∅, univ} : Set (Finset (Fin N)))) (i j : Fin N) : pairDiff S i j = 0 := by
  rcases hS with rfl | rfl <;> simp [pairDiff, ind]

-- Exactly the two singletons `{i}` and `{j}` separate `i` from `j`.
private theorem sum_pairDiff_singleton {i j : Fin N} (hij : i ≠ j) :
    ∑ v, pairDiff {v} i j = 2 := by
  have h : ∀ v, pairDiff {v} i j = (if i = v then 1 else 0) + (if j = v then 1 else 0) := by
    intro v
    simp only [pairDiff, ind, mem_singleton]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hij
    · norm_num
    · norm_num
    · norm_num
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  norm_num

-- The first-order expansion of the fixation probability in `r` at `r = 1`; part 1 of
-- `fixationProb_weakSelection` is this expansion with `r = 1 + δ`.
theorem isBigO_fixationProb_sub_sub (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hloop : ∀ i, W i i = 0) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    {τ : Fin N → Fin N → ℝ} (hτ : IsCoalescenceTime W τ) :
    (fun r => fixationProb W r - 1 / N - (r - 1) * ((effectivePopSize W τ - 2) / (2 * N)))
      =O[𝓝 1] fun r => (r - 1) ^ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpos := vertexWeight_pos hN hW hsymm hconn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hP, -, hreach⟩ := absorption_hyp hN hW hsymm hconn one_pos
  have huniq : ∀ {s M₁ M₂ : Finset (Fin N) → ℝ},
      IsPoisson (transitionMatrix W 1) {∅, univ} s M₁ →
        IsPoisson (transitionMatrix W 1) {∅, univ} s M₂ → M₁ = M₂ := fun h₁ h₂ =>
    (Matrix.existsUnique_poisson hP hreach _ 0).unique h₁ h₂
  -- the neutral absorption probabilities
  have hh1 : ∀ S, (limUnder atTop fun n => (transitionMatrix W 1 ^ n) S univ) = phi W S :=
    fun S => by
      rw [phi_eq_sum]
      exact fixationProbFrom_one hN hW hsymm hconn S
  -- the first-order coefficient `h'` of the absorption probabilities
  obtain ⟨h', hh'⟩ := (Matrix.existsUnique_poisson hP hreach
    (fun S => ∑ T, transitionDeriv W S T * phi W T) 0).exists
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), transitionMatrix W t ∈ Matrix.rowStochastic ℝ (Finset (Fin N)) ∧
      (∀ b ∈ ({∅, univ} : Set (Finset (Fin N))), transitionMatrix W t b b = 1) ∧
      ∀ S ∉ ({∅, univ} : Set (Finset (Fin N))),
        ∃ n, ∃ b ∈ ({∅, univ} : Set (Finset (Fin N))), 0 < (transitionMatrix W t ^ n) S b :=
    (eventually_gt_nhds one_pos).mono fun t ht => absorption_hyp hN hW hsymm hconn ht
  have hexp : ∀ S, (fun t => fixationProbFrom W t S - fixationProbFrom W 1 S - (t - 1) * h' S)
      =O[𝓝 1] fun t => (t - 1) ^ 2 := fun S =>
    Matrix.isBigO_limUnder_pow_apply_sub_sub (P := fun t => transitionMatrix W t) (z := univ)
      (Or.inr rfl) hev (isBigO_transitionMatrix_sub_sub hsymm hpos) hh'.2
      (fun x hx => by rw [hh'.1 x hx]; simp only [hh1]) S
  have havg : (fun t => fixationProb W t - fixationProb W 1 -
      (t - 1) * ((N : ℝ)⁻¹ * ∑ v, h' {v})) =O[𝓝 1] fun t => (t - 1) ^ 2 := by
    have := (isBigO_sum_sub_sub_sq univ (f := fun v t => fixationProbFrom W t {v})
      (a := fun v => fixationProbFrom W 1 {v}) (b := fun v => h' {v})
      fun v _ => hexp {v}).const_mul_left (N : ℝ)⁻¹
    refine this.congr_left fun t => ?_
    simp only [fixationProb, Fintype.card_fin]
    ring
  -- the Poisson solutions `M_ij` with the sources `(x_i - x_j)²`
  have hMex : ∀ i j, ∃ M : Finset (Fin N) → ℝ,
      IsPoisson (transitionMatrix W 1) {∅, univ} (fun S => pairDiff S i j) M := fun i j =>
    (Matrix.existsUnique_poisson hP hreach (fun S => pairDiff S i j) 0).exists
  choose M hM using hMex
  -- `h'` is the combination `(2N)⁻¹ ∑_i ∑_j c_ij M_ij`
  have hF : IsPoisson (transitionMatrix W 1) {∅, univ}
      (fun S => ∑ i, ∑ j, (2 * N : ℝ)⁻¹ * pairWeight W i j * pairDiff S i j)
      (fun S => ∑ i, ∑ j, (2 * N : ℝ)⁻¹ * pairWeight W i j * M i j S) := by
    have := IsPoisson.sum univ fun i _ => IsPoisson.sum univ fun j _ =>
      (hM i j).const_mul ((2 * N : ℝ)⁻¹ * pairWeight W i j)
    exact this
  have hsrc : (fun S => ∑ T, transitionDeriv W S T * phi W T) =
      fun S => ∑ i, ∑ j, (2 * N : ℝ)⁻¹ * pairWeight W i j * pairDiff S i j := by
    funext S
    rw [sum_transitionDeriv_mul_phi hsymm hpos, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hh'F : h' = fun S => ∑ i, ∑ j, (2 * N : ℝ)⁻¹ * pairWeight W i j * M i j S :=
    huniq (hsrc ▸ hh') hF
  -- the Poisson solutions are symmetric and vanish on the diagonal
  have hMsymm : ∀ i j, M i j = M j i := fun i j => huniq (hM i j) (by
    have hs : (fun S => pairDiff S j i) = fun S => pairDiff S i j :=
      funext fun S => pairDiff_comm S j i
    rw [← hs]
    exact hM j i)
  have hMdiag : ∀ i, M i i = fun _ => 0 := fun i => huniq (hM i i)
    ⟨fun x _ => by simp [pairDiff_self], fun _ _ => rfl⟩
  -- the identity `(x_i - x_j)² = (2/N) M_ij - (1/N) ∑_k (p_ik M_kj + p_jk M_ik)` for `i ≠ j`
  set σ : Fin N → Fin N → ℝ := fun i j => ∑ v, M i j {v} with hσ
  have hrec : ∀ i j, i ≠ j →
      2 = 2 / N * σ i j + ∑ k, (-(N : ℝ)⁻¹ * transProb W i k * σ k j +
        -(N : ℝ)⁻¹ * transProb W j k * σ i k) := by
    intro i j hij
    have hG := (((hM i j).const_mul (2 / N)).add (IsPoisson.sum univ fun k _ =>
      ((hM k j).const_mul (-(N : ℝ)⁻¹ * transProb W i k)).add
        ((hM i k).const_mul (-(N : ℝ)⁻¹ * transProb W j k))))
    have hsrc' : (fun S => 2 / N * pairDiff S i j + ∑ k, (-(N : ℝ)⁻¹ * transProb W i k *
        pairDiff S k j + -(N : ℝ)⁻¹ * transProb W j k * pairDiff S i k)) =
        fun S => pairDiff S i j - ∑ T, transitionMatrix W 1 S T * pairDiff T i j := by
      funext S
      rw [sum_transitionMatrix_one_mul_pairDiff hsymm hpos hij]
      have e : ∑ k, (-(N : ℝ)⁻¹ * transProb W i k * pairDiff S k j +
          -(N : ℝ)⁻¹ * transProb W j k * pairDiff S i k) =
          -(N : ℝ)⁻¹ *
            ∑ k, (transProb W i k * pairDiff S k j + transProb W j k * pairDiff S i k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [e]
      field_simp
      ring
    rw [hsrc'] at hG
    have hm : IsPoisson (transitionMatrix W 1) {∅, univ}
        (fun S => pairDiff S i j - ∑ T, transitionMatrix W 1 S T * pairDiff T i j)
        (fun S => pairDiff S i j) :=
      ⟨fun x _ => by ring, fun b hb => pairDiff_of_mem_absorbing hb i j⟩
    have heq := huniq hm hG
    have hsum := congrArg (fun F => ∑ v, F {v}) heq
    simp only [sum_pairDiff_singleton hij] at hsum
    refine hsum.trans ?_
    rw [sum_add_distrib, Finset.sum_comm]
    simp only [hσ, mul_sum, sum_add_distrib]
  set η : Fin N → Fin N → ℝ := fun i j => (N : ℝ)⁻¹ * σ i j with hη
  have hηcoal : IsCoalescenceTime W η := by
    refine ⟨fun i => by simp [hη, hσ, hMdiag], fun i j hij => ?_⟩
    have h := hrec i j hij
    have hsk : ∀ k, σ k j = σ j k := fun k => by simp only [hσ, hMsymm k j]
    have hA : ∑ k, (-(N : ℝ)⁻¹ * transProb W i k * σ k j + -(N : ℝ)⁻¹ * transProb W j k * σ i k) =
        -(N : ℝ)⁻¹ * ∑ k, (transProb W i k * σ j k + transProb W j k * σ i k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [hsk k]; ring
    have hB : ∑ k, (transProb W i k * ((N : ℝ)⁻¹ * σ j k) + transProb W j k * ((N : ℝ)⁻¹ * σ i k)) =
        (N : ℝ)⁻¹ * ∑ k, (transProb W i k * σ j k + transProb W j k * σ i k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [hA] at h
    change (N : ℝ)⁻¹ * σ i j = 1 + (∑ k, (transProb W i k * ((N : ℝ)⁻¹ * σ j k) +
      transProb W j k * ((N : ℝ)⁻¹ * σ i k))) / 2
    rw [hB]
    linear_combination (-1 / 2 : ℝ) * h
  have hητ := isCoalescenceTime_unique hN hW hsymm hconn hηcoal hτ
  -- the first-order coefficient
  have hcoef : (N : ℝ)⁻¹ * ∑ v, h' {v} = (effectivePopSize W τ - 2) / (2 * N) := by
    have h1 : (N : ℝ)⁻¹ * ∑ v, h' {v} =
        (2 * N : ℝ)⁻¹ * ∑ i, ∑ j, pairWeight W i j * η i j := by
      rw [hh'F]
      simp only [hη, hσ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring
    have h2 : ∑ i, ∑ j, pairWeight W i j * τ i j =
        ∑ v, statDist W v * ∑ i, ∑ j, transProb W v i * transProb W v j * τ i j := by
      simp only [pairWeight, sum_mul, mul_sum]
      calc ∑ i, ∑ j, ∑ v, statDist W v * transProb W v i * transProb W v j * τ i j
          = ∑ i, ∑ v, ∑ j, statDist W v * transProb W v i * transProb W v j * τ i j :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ v, ∑ i, ∑ j, statDist W v * transProb W v i * transProb W v j * τ i j :=
            sum_comm
        _ = _ := sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            ring
    rw [h1, hητ, h2, sum_statDist_mul_sum_sum_transProb_mul hN hW hsymm hloop hconn hτ]
    field_simp
  refine havg.congr_left fun t => ?_
  rw [fixationProb_one hN hW hsymm hconn, hcoef]

-- The complete-graph closed form, written without the removable singularity at `r = 1`.
private noncomputable def completeFixationSmooth (N : ℕ) (r : ℝ) : ℝ :=
  ((N : ℝ) - 1) / N * (∑ k ∈ range (N - 1), r⁻¹ ^ k)⁻¹

private theorem completeFixation_eq {r : ℝ} (hr1 : r ≠ 1) :
    completeFixation N r = completeFixationSmooth N r := by
  unfold completeFixation completeFixationSmooth moranFixation
  congr 1
  have hq : (1 : ℝ) - r⁻¹ ≠ 0 := by
    intro h
    apply hr1
    have : r⁻¹ = 1 := by linarith
    exact inv_eq_one.1 this
  rw [← mul_neg_geom_sum r⁻¹ (N - 1), div_mul_cancel_left₀ hq]

-- The second-order expansion of the complete-graph closed form at `r = 1`.
private theorem isBigO_completeFixationSmooth (hN : 2 ≤ N) :
    (fun r => completeFixationSmooth N r - 1 / N - (r - 1) * (((N : ℝ) - 2) / (2 * N)))
      =O[𝓝 1] fun r => (r - 1) ^ 2 := by
  have hid : (fun r : ℝ => r - 1 - (r - 1) * 1) =O[𝓝 1] fun r => (r - 1) ^ 2 :=
    (isBigO_zero (fun r : ℝ => (r - 1) ^ 2) (𝓝 1)).congr_left fun r => by ring
  have hinv := isBigO_inv_sub_sub_sq (f := fun r => r) hid one_ne_zero
  have hsum := isBigO_sum_sub_sub_sq (range (N - 1)) (f := fun k r => r⁻¹ ^ k)
    (a := fun k => (1 : ℝ)⁻¹ ^ k) (b := fun k => (k : ℝ) * (1 : ℝ)⁻¹ ^ (k - 1) * (-1 / 1 ^ 2))
    fun k _ => isBigO_pow_sub_sub_sq hinv k
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hG1 : ∑ k ∈ range (N - 1), (1 : ℝ)⁻¹ ^ k = (N : ℝ) - 1 := by
    simp [hNcast]
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hGinv := isBigO_inv_sub_sub_sq hsum (by rw [hG1]; exact hNm1)
  have hb : ∑ k ∈ range (N - 1), (k : ℝ) * (1 : ℝ)⁻¹ ^ (k - 1) * (-1 / 1 ^ 2) =
      -(((N : ℝ) - 1) * ((N : ℝ) - 2) / 2) := by
    have h2 : (∑ k ∈ range (N - 1), (k : ℝ)) * 2 = ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_range_id_mul_two (N - 1))
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
      rw [h, hNcast, Nat.cast_sub (by omega), hNcast]
      ring
    simp only [inv_one, one_pow, mul_one, one_pow, div_one, mul_neg, sum_neg_distrib]
    rw [neg_inj]
    linear_combination h2 / 2
  refine (hGinv.const_mul_left (((N : ℝ) - 1) / N)).congr_left fun r => ?_
  rw [hG1, hb]
  have hNne : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  simp only [completeFixationSmooth]
  field_simp

/-- **Coalescence-time formula for weak-selection fixation under death-Birth updating**
(Allen et al. 2020, Eqs. (4)–(10)) (not read; unverified).
Let $G$ be a connected weighted undirected graph on
$N \ge 2$ vertices with symmetric nonnegative weights and no self-loops, and let $\tau$ solve the
coalescence-time equations. Then with $r = 1 + \delta$, the death-Birth fixation probability
$\rho_G$ of a uniformly placed single mutant satisfies
$\rho_G(1 + \delta) = 1 / N + \delta (N_{\mathrm{eff}} - 2) / (2N) + O(\delta^2)$ as $\delta \to 0$,
where $N_{\mathrm{eff}} = \sum_i \pi_i \tau_i$ is the effective population size. Let
$c_N(r) = ((N - 1) / N) (1 - r^{-1}) / (1 - r^{-(N-1)})$ be the complete-graph closed form
(`completeFixation`). If $N_{\mathrm{eff}} > N$, there are $a < 1 < b$ with $\rho_G(r) < c_N(r)$ for
$a < r < 1$ and $\rho_G(r) > c_N(r)$ for $1 < r < b$; if $N_{\mathrm{eff}} < N$, there are
$a < 1 < b$ with $\rho_G(r) > c_N(r)$ for $a < r < 1$ and $\rho_G(r) < c_N(r)$ for $1 < r < b$.
In the source's terms, $G$ is an amplifier of weak selection in the first case and a suppressor
of weak selection in the second. That $c_N(r)$ is the death-Birth fixation probability
$\rho_{K_N}(r)$ of the complete graph for $r \ne 1$ (the source's Eq. (1)) is not proved here.

Source: Allen et al. (2020), Eqs. (4)–(10) and S1 Appendix. -/
theorem fixationProb_weakSelection {N : ℕ} (hN : 2 ≤ N)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hloop : ∀ i, W i i = 0)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    (τ : Fin N → Fin N → ℝ) (hτ : IsCoalescenceTime W τ) :
    ((fun δ => fixationProb W (1 + δ) -
      (1 / (N : ℝ) + δ * (effectivePopSize W τ - 2) / (2 * (N : ℝ)))) =O[𝓝 0]
      fun δ => δ ^ 2) ∧
    ((N : ℝ) < effectivePopSize W τ →
      ∃ a b : ℝ, a < 1 ∧ 1 < b ∧
        (∀ r, a < r → r < 1 → fixationProb W r < completeFixation N r) ∧
        (∀ r, 1 < r → r < b → completeFixation N r < fixationProb W r)) ∧
    (effectivePopSize W τ < (N : ℝ) →
      ∃ a b : ℝ, a < 1 ∧ 1 < b ∧
        (∀ r, a < r → r < 1 → completeFixation N r < fixationProb W r) ∧
        (∀ r, 1 < r → r < b → fixationProb W r < completeFixation N r)) := by
  have hA := isBigO_fixationProb_sub_sub hN hW hsymm hloop hconn hτ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the difference with the complete graph, `(r - 1) (N_eff - N) / (2N) + O((r - 1)²)`
  set κ := (effectivePopSize W τ - N) / (2 * N) with hκ
  have hE : (fun r => (fixationProb W r - completeFixationSmooth N r) - (r - 1) * κ) =O[𝓝 1]
      fun r => (r - 1) ^ 2 :=
    (hA.sub (isBigO_completeFixationSmooth hN)).congr_left fun r => by
      rw [hκ]
      field_simp
      ring
  -- `E r = ρ_G(r) - ρ_{K_N}(r)` vanishes at `1` and has derivative `κ` there
  obtain ⟨hE1, hEd⟩ := hasDerivAt_of_isBigO_sub_sub_sq
    (f := fun r => fixationProb W r - completeFixationSmooth N r) (a := 0) (b := κ) (x₀ := 1)
    (hE.congr_left fun r => by ring)
  have hE1' : fixationProb W 1 - completeFixationSmooth N 1 = 0 := hE1
  have hcmp : ∀ r, r ≠ 1 →
      fixationProb W r - completeFixation N r = fixationProb W r - completeFixationSmooth N r :=
    fun r hr1 => by rw [completeFixation_eq hr1]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · -- part 1: substitute `r = 1 + δ`
    have hg : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    refine (hA.comp_tendsto hg).congr (fun δ => ?_) (fun δ => ?_)
    · simp only [Function.comp, add_sub_cancel_left]
      ring
    · simp only [Function.comp, add_sub_cancel_left]
  · -- part 2: `κ > 0`
    have hκpos : 0 < κ := div_pos (by linarith) (by positivity)
    obtain ⟨hR, hL⟩ := MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hEd hκpos
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR
    obtain ⟨a, ha, has⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hL
    refine ⟨a, b, ha, hb, fun r h1 h2 => ?_, fun r h1 h2 => ?_⟩
    · have h' := has ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h'
      have := hcmp r h2.ne
      linarith
    · have h' := hbs ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h'
      have := hcmp r h1.ne'
      linarith
  · -- part 3: `κ < 0`
    have hκneg : κ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    obtain ⟨hR, hL⟩ := MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hEd hκneg
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR
    obtain ⟨a, ha, has⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hL
    refine ⟨a, b, ha, hb, fun r h1 h2 => ?_, fun r h1 h2 => ?_⟩
    · have h' := has ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h'
      have := hcmp r h2.ne
      linarith
    · have h' := hbs ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h'
      have := hcmp r h1.ne'
      linarith

end Expansion

end Domains.Biology.Ecology.DeathBirthWeakSelection
