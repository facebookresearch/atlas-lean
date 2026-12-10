/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.IsothermalTheorem
public import Domains.Biology.Ecology.StarGraphMoran
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplifiers of natural selection under uniform and temperature initialization

A population of `N` individuals lives on the vertices of a graph with nonnegative edge weights
`w_ij`, directed edges and self-loops allowed. In the birth-death Moran process an individual is
chosen to reproduce with probability proportional to its fitness, `r` for a mutant and `1` for a
resident, and its offspring replaces the individual at `j` with probability `w_ij / ∑_l w_il`,
where `i` is the parent (`BdDbMoran.bdMatrix`). The temperature of a vertex `h` is
`t_h = ∑_i w_ih / ∑_j w_ij`. A single mutant is placed at a uniformly random vertex (uniform
initialization) or at `h` with probability `t_h / N` (temperature initialization), and the
fixation probabilities are `ρ(G, r, U)` and `ρ(G, r, T)`. A graph is an amplifier when its fixation
probability exceeds that of the complete graph `K_N`, `(1 - 1/r) / (1 - 1/r^N)`, for every
`r > 1`, and a sequence of graphs of increasing size is a strong amplifier when its fixation
probability tends to `1` for every fixed `r > 1` (Pavlogiannis, Tkadlec, Chatterjee and Nowak).

## Main definitions

* `temperature`, `uniformFixation`, `temperatureFixation`: the temperature of a vertex and the
  fixation probabilities under the two initialization schemes.
* `IsUniformAmplifier`, `IsTemperatureAmplifier`: amplifiers under each scheme.
* `IsStrongUniformAmplifier`, `IsStrongTemperatureAmplifier`: strong amplifiers under each scheme.

## Main results

* `sum_temperature`: with positive row sums, the temperatures sum to `N`.
* `complete_fixation`: on `K_N` with `N ≥ 2`, both fixation probabilities are
  `(1 - 1/r) / (1 - 1/r^N)` for `r > 0` with `r ≠ 1`, which tends to `1 - 1/r` as `N → ∞` for
  `r > 1`.
* `isothermal_fixation`: a strongly connected isothermal graph with nonnegative weights and
  positive row sums has the fixation probability of `K_N` under both schemes, so it is no
  amplifier.
* `twoCliques_fixation`: two disjoint copies of `K_m`, `m ≥ 2`, form an isothermal graph that is
  not strongly connected, on which a single mutant never fixes.
* `star_fixation`: for `N ≥ 3` the star `S_N` is a uniform amplifier, and its fixation probability
  under temperature initialization is below that of `K_N` for every `r > 1`; for every fixed
  `r > 1`, `ρ(S_N, r, U) → 1 - 1/r^2` and `ρ(S_N, r, T) → 0`; and `S_2 = K_2`.

## Implementation notes

The fixation probability from a set `S` is `BdDbMoran.fixationProbFrom (bdMatrix W r) S`, the
limit of the probability `Pⁿ(S, V)` of fixation within `n` steps. For nonnegative weights with
positive row sums these limits solve the absorption equations of `IsothermalTheorem` for the
row-normalized weights (`isFixationFunction_fixationProbFrom`). For an isothermal graph those
weights are doubly stochastic, and strong connectivity carries over to them, so
`IsothermalTheorem.average_fixation_eq_moranFixation` gives the isothermal case. The complete
graph is the case of `BdDbMoran.fixationProbFrom_bd_db_of_isSymm_of_regular` with symmetric
weights of common row sum `N - 1`. For the two cliques, the mutant sets inside one copy form a
family that no step leaves. For the star, the process on the unit weights of the edges is the
birth-death Moran process of `BirthDeathMoran` on `SimpleGraph.starGraph`
(`BdDbMoran.birthDeath_transitionMatrix_eq_bdMatrix`), whose fixation probabilities from a leaf and
from the centre are given by
`StarGraphMoran.fixationProb_starGraph`. With `x = 1/r`, `n = N - 1`, `a = n + x` and
`b = n x + 1`, its constants are `h_c = x a / b` and `h_l = x b / a`. The uniform comparison then
reduces, by Bernoulli's inequality for `(b / a)^{n - 1}`, to `∑_{k ≤ n - 2} x^k > (n - 1) x^n`,
and the temperature comparison to `n (1 + x)^2 < a b`, which holds because
`a b - n (1 + x)^2 = (n - 1)^2 x`.

## References

* A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong
  amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71.
* J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of
  natural selection", Nat. Commun. 12 (2021) 4009.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.AmplifierInitialization

open Domains.Biology.Ecology.BdDbMoran (bdMatrix bdWeight fixationProbFrom replacementMatrix
  bdMatrix_mem_rowStochastic sum_bdWeight sum_replacementMatrix_mul replacementMatrix_univ_univ
  replacementMatrix_empty_empty)
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation IsFixationFunction
  average_fixation_eq_moranFixation)

variable {N : ℕ}

/-! ### Temperature and the two initialization schemes -/

/-- **Temperature of a vertex.** For a real $N \times N$ matrix `W`, writing $w_{ij}$ for `W i j`,
the weight of the edge from $i$ to $j$ (self-loops $w_{ii}$ included), the temperature of the
vertex $h$ is $t_h = \sum_i \frac{w_{ih}}{\sum_j w_{ij}}$, where a term whose row sum
$\sum_j w_{ij}$ is $0$ counts as $0$. For nonnegative weights with positive row sums,
$w_{ih} / \sum_j w_{ij}$ is the probability that the offspring of the individual at $i$ is placed
on $h$, so $t_h$ is the expected number of offspring placed on $h$ when every individual
reproduces once.

Source: introduced here, for the temperature of A. Pavlogiannis, J. Tkadlec, K. Chatterjee and
M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary
graph theory", Commun. Biol. 1 (2018) 71 (the version read: the copy in PubMed Central), Methods,
"Initialization scheme", Eq. (1), which is stated there for directed graphs with nonnegative edge
weights and self-loops. -/
noncomputable def temperature (W : Matrix (Fin N) (Fin N) ℝ) (h : Fin N) : ℝ :=
  ∑ i, W i h / ∑ j, W i j

/-- **Temperatures sum to the number of vertices.** For a real $N \times N$ matrix `W` of edge
weights whose rows all have a positive sum, $\sum_h t_h = N$.

Source's version: Pavlogiannis, Tkadlec, Chatterjee and Nowak note that the temperatures sum to the
number of vertices, for weights that sum to $1$ over the edges leaving each vertex (Supplementary
Note 1, Section 3.2). The form for any positive row sums is derived here.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily
strong amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71,
Supplementary Note 1, Section 3.2 (the version read: the Supplementary Information file in PubMed
Central). -/
theorem sum_temperature {W : Matrix (Fin N) (Fin N) ℝ} (hpos : ∀ i, 0 < ∑ j, W i j) :
    ∑ h, temperature W h = N := by
  unfold temperature
  rw [Finset.sum_comm]
  have : ∀ i, ∑ h, W i h / ∑ j, W i j = 1 := fun i => by
    rw [← sum_div, div_self (hpos i).ne']
  simp [this]

/-- **Fixation probability under uniform initialization.** For a real $N \times N$ matrix `W` of
edge weights and a mutant fitness $r$, $\rho(W, r, U) = \frac{1}{N} \sum_v \rho_v$, where $\rho_v$
is the limit as $n \to \infty$ of the $n$-step transition weight of the birth-death Moran process
on `W` (`bdMatrix W r`) from the state with a single mutant at $v$ to the state in which every
vertex holds a mutant, or an unspecified value when that limit does not exist. In each step of the
process an individual is chosen with weight proportional to its fitness, $r$ for a mutant and $1$
for a resident, and its offspring replaces the individual at $j$ with weight
$w_{ij} / \sum_l w_{il}$, where $i$ is the parent. For nonnegative weights with positive row sums,
$r > 0$ and $N \ge 1$, $\rho_v$ is the probability that a single mutant placed at $v$ fixes, and
$\rho(W, r, U)$ is the fixation probability of a single mutant placed at a uniformly random vertex.

Source: introduced here, for the fixation probability $\rho(G, r, U)$ of A. Pavlogiannis,
J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of
natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71 (the version read:
the copy in PubMed Central), Methods, "Model", "Initialization scheme" and "Amplifiers", which is
stated there for directed graphs with nonnegative edge weights and self-loops and for $r > 1$. -/
noncomputable def uniformFixation (W : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) : ℝ :=
  (∑ v, fixationProbFrom (bdMatrix W r) {v}) / N

/-- **Fixation probability under temperature initialization.** For a real $N \times N$ matrix `W`
of edge weights and a mutant fitness $r$, $\rho(W, r, T) = \sum_h \frac{t_h}{N} \rho_h$, where
$t_h$ is the temperature of $h$ (`temperature W h`) and $\rho_h$ is the limit as $n \to \infty$ of
the $n$-step transition weight of the birth-death Moran process on `W` (`bdMatrix W r`) from the
state with a single mutant at $h$ to the state in which every vertex holds a mutant, or an
unspecified value when that limit does not exist. For nonnegative weights with positive row sums,
$r > 0$ and $N \ge 1$, $\rho_h$ is the probability that a single mutant placed at $h$ fixes, and
$\rho(W, r, T)$ is the fixation probability of a single mutant placed at $h$ with probability
$t_h / N$.

Source: introduced here, for the fixation probability $\rho(G, r, T)$ of A. Pavlogiannis,
J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of
natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71 (the version read:
the copy in PubMed Central), Methods, "Model", "Initialization scheme" and "Amplifiers", which is
stated there for directed graphs with nonnegative edge weights and self-loops and for $r > 1$. -/
noncomputable def temperatureFixation (W : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) : ℝ :=
  ∑ h, temperature W h / N * fixationProbFrom (bdMatrix W r) {h}

/-! ### Amplifiers -/

/-- **Uniform amplifier.** A real $N \times N$ matrix `W` of edge weights is a uniform amplifier if
its fixation probability under uniform initialization exceeds that of the complete graph $K_N$:
$\rho(W, r, U) > (1 - 1/r) / (1 - 1/r^N)$ (`moranFixation r N`) for every $r > 1$.

Source: introduced here, for the unif-amplifiers of A. Pavlogiannis, J. Tkadlec, K. Chatterjee and
M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary
graph theory", Commun. Biol. 1 (2018) 71 (the version read: the copy in PubMed Central), Methods,
"Amplifiers", Eq. (2) and the sentence after it, which are stated there for directed graphs with
nonnegative edge weights and self-loops. -/
def IsUniformAmplifier (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ r : ℝ, 1 < r → moranFixation r N < uniformFixation W r

/-- **Temperature amplifier.** A real $N \times N$ matrix `W` of edge weights is a temperature
amplifier if its fixation probability under temperature initialization exceeds that of the
complete graph $K_N$: $\rho(W, r, T) > (1 - 1/r) / (1 - 1/r^N)$ (`moranFixation r N`) for every
$r > 1$.

Source: introduced here, for the temp-amplifiers of A. Pavlogiannis, J. Tkadlec, K. Chatterjee and
M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary
graph theory", Commun. Biol. 1 (2018) 71 (the version read: the copy in PubMed Central), Methods,
"Amplifiers", Eq. (2) and the sentence after it, which are stated there for directed graphs with
nonnegative edge weights and self-loops. -/
def IsTemperatureAmplifier (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ r : ℝ, 1 < r → moranFixation r N < temperatureFixation W r

/-- **Strong uniform amplifier.** A sequence of real matrices `W i` of edge weights on `N i`
vertices is a strong uniform amplifier if the sizes increase (`N` is strictly increasing) and, for
every fixed $r > 1$, $\rho(W_i, r, U) \to 1$ as $i \to \infty$.

Source: introduced here, for the strong unif-amplifiers of A. Pavlogiannis, J. Tkadlec,
K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection
using evolutionary graph theory", Commun. Biol. 1 (2018) 71 (the version read: the copy in PubMed
Central), Methods, "Amplifiers", which are stated there for sequences of graphs of increasing
size. -/
def IsStrongUniformAmplifier (N : ℕ → ℕ) (W : ∀ i, Matrix (Fin (N i)) (Fin (N i)) ℝ) : Prop :=
  StrictMono N ∧ ∀ r : ℝ, 1 < r → Tendsto (fun i => uniformFixation (W i) r) atTop (𝓝 1)

/-- **Strong temperature amplifier.** A sequence of real matrices `W i` of edge weights on `N i`
vertices is a strong temperature amplifier if the sizes increase (`N` is strictly increasing) and,
for every fixed $r > 1$, $\rho(W_i, r, T) \to 1$ as $i \to \infty$.

Source: introduced here, for the strong temp-amplifiers of A. Pavlogiannis, J. Tkadlec,
K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection
using evolutionary graph theory", Commun. Biol. 1 (2018) 71 (the version read: the copy in PubMed
Central), Methods, "Amplifiers", which are stated there for sequences of graphs of increasing
size. -/
def IsStrongTemperatureAmplifier (N : ℕ → ℕ) (W : ∀ i, Matrix (Fin (N i)) (Fin (N i)) ℝ) :
    Prop :=
  StrictMono N ∧ ∀ r : ℝ, 1 < r → Tendsto (fun i => temperatureFixation (W i) r) atTop (𝓝 1)

/-! ### The fixation probabilities solve the absorption equations -/

section Absorption

variable {W : Matrix (Fin N) (Fin N) ℝ} {r : ℝ}

-- The row-normalized weights `w_ij / ∑_l w_il`.
noncomputable def normalize (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => W i j / ∑ l, W i l

-- For nonnegative weights with positive row sums, `r > 0` and `N ≥ 1`, the fixation
-- probabilities solve the absorption equations of the Moran process on the row-normalized weights.
theorem isFixationFunction_fixationProbFrom (hN : 0 < N) (hW : ∀ i j, 0 ≤ W i j)
    (hpos : ∀ i, 0 < ∑ j, W i j) (hr : 0 < r) :
    IsFixationFunction r (normalize W) (fun S => fixationProbFrom (bdMatrix W r) S) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hP := bdMatrix_mem_rowStochastic hW hr hpos
  have hU : bdMatrix W r univ univ = 1 := replacementMatrix_univ_univ (sum_bdWeight hr hpos)
  have hE : bdMatrix W r ∅ ∅ = 1 := replacementMatrix_empty_empty (sum_bdWeight hr hpos)
  have hne : (∅ : Finset (Fin N)) ≠ univ := by
    intro h
    have : (⟨0, hN⟩ : Fin N) ∈ (univ : Finset (Fin N)) := mem_univ _
    rw [← h] at this
    simp at this
  refine ⟨Matrix.limUnder_pow_apply_eq_zero_of_absorbing hP hE hne,
    Matrix.limUnder_pow_apply_self_of_absorbing hP hU, fun S _ _ => ?_⟩
  change fixationProbFrom (bdMatrix W r) S = _
  unfold fixationProbFrom
  rw [Matrix.limUnder_pow_apply_eq_sum_of_absorbing hP hU S]
  change ∑ T, replacementMatrix (bdWeight W r) S T * fixationProbFrom (bdMatrix W r) T = _
  rw [sum_replacementMatrix_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [bdWeight, normalize, WantedExt.Biology.Ecology.IsothermalTheoremWanted.totalFitness,
    WantedExt.Biology.Ecology.IsothermalTheoremWanted.fitness,
    WantedExt.Biology.Ecology.IsothermalTheoremWanted.replace,
    Domains.Biology.Ecology.DeathBirthMoran.fitness,
    Domains.Biology.Ecology.DeathBirthMoran.replace]
  rfl

end Absorption

/-! ### The complete graph -/

section Complete

-- The unit weights of the edges of the complete graph `K_N`, without self-loops.
def completeWeights (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j => if i = j then 0 else 1

-- A sum of `1` over the vertices other than `i`.
private theorem sum_ite_eq_zero_else_one (i : Fin N) :
    ∑ j, (if i = j then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
  have h : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := fun j => by
    split_ifs <;> ring
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sum_ite_eq, mem_univ, ↓reduceIte]

private theorem sum_completeWeights (i : Fin N) : ∑ j, completeWeights N i j = (N : ℝ) - 1 :=
  sum_ite_eq_zero_else_one i

private theorem temperature_completeWeights (hN : 2 ≤ N) (h : Fin N) :
    temperature (completeWeights N) h = 1 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold temperature
  simp only [sum_completeWeights, ← sum_div]
  have hcol : ∑ i, completeWeights N i h = (N : ℝ) - 1 := by
    rw [← sum_ite_eq_zero_else_one h]
    exact sum_congr rfl fun i _ => by simp only [completeWeights, eq_comm]
  rw [hcol, div_self hN1]

-- `ρ(W, r, U)` and `ρ(W, r, T)` for weights whose fixation probabilities from the single mutants
-- and whose temperatures are all equal.
private theorem fixation_of_const {W : Matrix (Fin N) (Fin N) ℝ} {r ρ : ℝ} (hN : 0 < N)
    (hρ : ∀ v, fixationProbFrom (bdMatrix W r) {v} = ρ) (ht : ∀ h, temperature W h = 1) :
    uniformFixation W r = ρ ∧ temperatureFixation W r = ρ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · simp only [uniformFixation, hρ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [temperatureFixation, hρ, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **On the complete graph, both initializations give the well-mixed fixation probability.**
Let $K_N$ be the complete graph on $N \ge 2$ vertices with unit weights and no self-loops
(`completeWeights N`). For every $r > 0$ with $r \ne 1$, every vertex of $K_N$ has temperature
$1$, and a single mutant of fitness $r$ fixes with probability $(1 - 1/r) / (1 - 1/r^N)$
(`moranFixation r N`) from every vertex, so
$\rho(K_N, r, U) = \rho(K_N, r, T) = (1 - 1/r) / (1 - 1/r^N)$. For every fixed $r > 1$ this
value tends to $1 - 1/r$ as $N \to \infty$.

Source's version: Pavlogiannis, Tkadlec, Chatterjee and Nowak work on the complete graph with
self-loops that describes the well-mixed population (Introduction; Fig. 1b). They state that there
a single mutant of relative fitness $r$ fixes with probability $(1 - 1/r) / (1 - 1/r^N)$, which
tends to $1 - 1/r$ for $r > 1$ (Introduction; Supplementary Note 1, Section 2.1), that this
probability does not depend on where the mutant arises (Supplementary Note 1, Section 2.1), and
that $\rho(K_N, r, U) = \rho(K_N, r, T) = (1 - 1/r) / (1 - 1/r^N) \to 1 - 1/r$ for mutants of
fitness $r > 1$ (Methods, "Amplifiers", Eq. (2)). Tkadlec, Pavlogiannis, Chatterjee and Nowak
state the value $(1 - 1/r) / (1 - 1/r^N)$ for $r > 1$ for the complete graph $K_N$ with all edges
of unit weight (Introduction, and Results, "Amplifiers and strong amplifiers"). The temperatures
are derived here, and so is the value on $K_N$ without self-loops for $0 < r < 1$.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily
strong amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71
(the version read: the copy in PubMed Central), Introduction, Fig. 1b and Methods, "Amplifiers",
Eq. (2), and Supplementary Note 1, Section 2.1 (the version read: the Supplementary Information
file in PubMed Central).

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of
natural selection", Nat. Commun. 12 (2021) 4009 (the version read: the copy in PubMed Central),
Introduction, and Results, "Amplifiers and strong amplifiers". -/
theorem complete_fixation {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    (∀ N : ℕ, 2 ≤ N → (∀ h, temperature (completeWeights N) h = 1) ∧
      (∀ v, fixationProbFrom (bdMatrix (completeWeights N) r) {v} = moranFixation r N) ∧
      uniformFixation (completeWeights N) r = moranFixation r N ∧
      temperatureFixation (completeWeights N) r = moranFixation r N) ∧
    (1 < r → Tendsto (fun N : ℕ => moranFixation r N) atTop (𝓝 (1 - r⁻¹))) := by
  refine ⟨fun N hN => ?_, fun hr' => ?_⟩
  · have hN0 : 0 < N := by omega
    have hW : ∀ i j, 0 ≤ completeWeights N i j := fun i j => by
      unfold completeWeights
      split_ifs <;> norm_num
    have hsymm : (completeWeights N).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, completeWeights, eq_comm]
    have hα : (0 : ℝ) < N - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hconn : (SimpleGraph.fromRel fun i j => 0 < completeWeights N i j).Connected := by
      have htop : (SimpleGraph.fromRel fun i j => 0 < completeWeights N i j) = ⊤ := by
        ext i j
        simp only [SimpleGraph.fromRel_adj, SimpleGraph.top_adj, completeWeights]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, Or.inl ?_⟩
          simp [h]
      rw [htop]
      have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
      exact SimpleGraph.connected_top
    have hρ : ∀ v, fixationProbFrom (bdMatrix (completeWeights N) r) {v} = moranFixation r N := by
      intro v
      have h := (BdDbMoran.fixationProbFrom_bd_db_of_isSymm_of_regular hW hsymm hα
        sum_completeWeights hconn hr hr {v}).2.1 hr1
      rw [h, card_singleton, pow_one, Fintype.card_fin]
      rfl
    have ht := temperature_completeWeights hN
    exact ⟨ht, hρ, fixation_of_const hN0 hρ ht⟩
  · have hx : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr'
    have hx0 : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
    have h := (tendsto_const_nhds (x := 1 - r⁻¹)).div
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx).const_sub 1) (by norm_num)
    rw [sub_zero, div_one] at h
    exact h

end Complete

/-! ### Isothermal graphs -/

section Isothermal

variable {W : Matrix (Fin N) (Fin N) ℝ}

-- Entrywise, `c W ≤ A` with `c ≥ 0` and nonnegative entries gives `c^k W^k ≤ A^k`.
private theorem pow_apply_ge {A : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ i j, 0 ≤ W i j) (hA : ∀ i j, c * W i j ≤ A i j) :
    ∀ k : ℕ, ∀ i j, c ^ k * (W ^ k) i j ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    have e1 : (W ^ (k + 1)) i j = ∑ l, (W ^ k) i l * W l j := by rw [pow_succ, Matrix.mul_apply]
    have e2 : (A ^ (k + 1)) i j = ∑ l, (A ^ k) i l * A l j := by rw [pow_succ, Matrix.mul_apply]
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have h1 := ih i l
    have h2 := hA l j
    have h3 : 0 ≤ c ^ k * (W ^ k) i l :=
      mul_nonneg (pow_nonneg hc k) (Matrix.pow_apply_nonneg hW k i l)
    calc c ^ (k + 1) * ((W ^ k) i l * W l j) = (c ^ k * (W ^ k) i l) * (c * W l j) := by ring
      _ ≤ (A ^ k) i l * A l j := mul_le_mul h1 h2 (mul_nonneg hc (hW l j)) (h3.trans h1)

/-- **Strongly connected isothermal graphs are not amplifiers.** Let $N \ge 1$ and let `W` be a
real $N \times N$ matrix of edge weights with nonnegative entries and positive row sums, strongly
connected (for all vertices $i$ and $j$, some power has $(W^k)_{ij} > 0$: every vertex reaches
every other along edges of positive weight) and isothermal (every vertex has temperature
$t_h = 1$). Then for every $r > 0$ with $r \ne 1$,
$\rho(W, r, U) = \rho(W, r, T) = (1 - 1/r) / (1 - 1/r^N)$ (`moranFixation r N`), so `W` is
neither a uniform nor a temperature amplifier.

Source's version: Pavlogiannis, Tkadlec, Chatterjee and Nowak state, citing Lieberman, Hauert and
Nowak, that the fixation probability of a wide class of population structures is the same as for
the well-mixed population (Introduction), that isothermal structures do not change it (Fig. 1c),
and they use this under both initialization schemes for the isothermal grid (Results, "Simulation
results"). The hypotheses of strong connectivity and positive row sums are added here.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily
strong amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71
(the version read: the copy in PubMed Central), Introduction, Fig. 1c and Results, "Simulation
results". -/
theorem isothermal_fixation (hN : 0 < N) (hW : ∀ i j, 0 ≤ W i j) (hpos : ∀ i, 0 < ∑ j, W i j)
    (hirr : ∀ i j, ∃ k : ℕ, 0 < (W ^ k) i j) (hiso : ∀ h, temperature W h = 1) :
    (∀ r : ℝ, 0 < r → r ≠ 1 →
      uniformFixation W r = moranFixation r N ∧ temperatureFixation W r = moranFixation r N) ∧
    ¬ IsUniformAmplifier W ∧ ¬ IsTemperatureAmplifier W := by
  -- the row-normalized weights are doubly stochastic and irreducible
  have hW' : ∀ i j, 0 ≤ normalize W i j := fun i j => div_nonneg (hW i j) (hpos i).le
  have hrow : ∀ i, ∑ j, normalize W i j = 1 := fun i => by
    simp only [normalize, ← sum_div, div_self (hpos i).ne']
  have hcol : ∀ j, ∑ i, normalize W i j = 1 := fun j => hiso j
  set T := ∑ i, ∑ j, W i j with hT
  have hTpos : 0 < T := sum_pos (fun i _ => hpos i) ⟨⟨0, hN⟩, mem_univ _⟩
  have hle : ∀ i, ∑ j, W i j ≤ T := fun i =>
    single_le_sum (f := fun i => ∑ j, W i j) (fun i _ => (hpos i).le) (mem_univ i)
  have hA : ∀ i j, T⁻¹ * W i j ≤ normalize W i j := fun i j => by
    rw [normalize, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (hW i j) (hpos i) (hle i)
  have hirr' : ∀ i j, ∃ k : ℕ, 0 < (normalize W ^ k) i j := fun i j => by
    obtain ⟨k, hk⟩ := hirr i j
    exact ⟨k, lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hTpos) k) hk)
      (pow_apply_ge (inv_pos.mpr hTpos).le hW hA k i j)⟩
  have hfix : ∀ r : ℝ, 0 < r → r ≠ 1 →
      uniformFixation W r = moranFixation r N ∧ temperatureFixation W r = moranFixation r N := by
    intro r hr hr1
    have hU : uniformFixation W r = moranFixation r N :=
      average_fixation_eq_moranFixation hN r hr hr1 (normalize W) hW' hrow hcol hirr' _
        (isFixationFunction_fixationProbFrom hN hW hpos hr)
    refine ⟨hU, ?_⟩
    rw [← hU]
    simp only [temperatureFixation, uniformFixation, hiso, sum_div]
    exact sum_congr rfl fun h _ => by ring
  refine ⟨hfix, fun hamp => ?_, fun hamp => ?_⟩
  · have := hamp 2 one_lt_two
    rw [(hfix 2 two_pos (by norm_num)).1] at this
    exact lt_irrefl _ this
  · have := hamp 2 one_lt_two
    rw [(hfix 2 two_pos (by norm_num)).2] at this
    exact lt_irrefl _ this

end Isothermal

/-! ### Two disjoint cliques -/

section TwoCliques

variable {m : ℕ}

-- The unit weights of the edges of two disjoint copies of `K_m` on `2m` vertices: two distinct
-- vertices are joined when both are among the first `m` or both are among the last `m`.
def twoCliques (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun i j => if i ≠ j ∧ ((i : ℕ) < m ↔ (j : ℕ) < m) then 1 else 0

-- The vertices in the copy of `i`.
private def block (m : ℕ) (i : Fin (2 * m)) : Finset (Fin (2 * m)) :=
  univ.filter fun j => ((i : ℕ) < m ↔ (j : ℕ) < m)

private theorem card_block (i : Fin (2 * m)) : #(block m i) = m := by
  unfold block
  by_cases hi : (i : ℕ) < m
  · simp only [hi, true_iff]
    rw [Fin.card_filter_val_lt]
    omega
  · simp only [hi, false_iff]
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin,
      Fin.card_filter_val_lt]
    omega

private theorem sum_twoCliques (hm : 1 ≤ m) (i : Fin (2 * m)) :
    ∑ j, twoCliques m i j = (m : ℝ) - 1 := by
  have h : ∑ j, twoCliques m i j = ∑ j, (if j ∈ (block m i).erase i then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [twoCliques, block, mem_erase, mem_filter, mem_univ, true_and, ne_comm]
  have hi : i ∈ block m i := by simp [block]
  rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
    card_erase_of_mem hi, card_block, Nat.cast_sub hm, Nat.cast_one]

private theorem twoCliques_symm (i j : Fin (2 * m)) : twoCliques m i j = twoCliques m j i := by
  unfold twoCliques
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2.symm⟩

-- A nonzero weight joins two vertices of the same copy.
private theorem same_block_of_ne_zero {i j : Fin (2 * m)} (h : twoCliques m i j ≠ 0) :
    ((i : ℕ) < m ↔ (j : ℕ) < m) := by
  unfold twoCliques at h
  split_ifs at h with hij
  · exact hij.2
  · exact absurd rfl h

/-- **Two disjoint cliques: fixation probability zero.** For $m \ge 2$, let $G$ be the graph on
$N = 2m$ vertices made of two disjoint copies of the complete graph $K_m$, the first on the
vertices $0, \dots, m - 1$ and the second on the others, with unit weights and no self-loops
(`twoCliques m`). Its weights are nonnegative with positive row sums and every vertex has
temperature $1$, so $G$ is isothermal, but it is not strongly connected: no power of its weight
matrix has a positive entry from a vertex of the first copy to a vertex of the second. For every
$r > 0$, a single mutant placed at any vertex fixes with probability $0$, so
$\rho(G, r, U) = \rho(G, r, T) = 0$.

Source's version: Pavlogiannis, Tkadlec, Chatterjee and Nowak construct their amplifiers from
connected graphs (Results, "Construction of strong amplifiers"), and Tkadlec, Pavlogiannis,
Chatterjee and Nowak place the population on a fixed connected graph (Results, "Model"). The
example, which shows that strong connectivity cannot be dropped from the isothermal case, is
derived here.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily
strong amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71
(the version read: the copy in PubMed Central), Results, "Construction of strong amplifiers".

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of
natural selection", Nat. Commun. 12 (2021) 4009 (the version read: the copy in PubMed Central),
Results, "Model". -/
theorem twoCliques_fixation (hm : 2 ≤ m) :
    (∀ i j, 0 ≤ twoCliques m i j) ∧ (∀ i, 0 < ∑ j, twoCliques m i j) ∧
      (∀ h, temperature (twoCliques m) h = 1) ∧
      (∀ i j : Fin (2 * m), (i : ℕ) < m → m ≤ (j : ℕ) → ∀ k : ℕ, (twoCliques m ^ k) i j = 0) ∧
      ∀ r : ℝ, 0 < r → (∀ v, fixationProbFrom (bdMatrix (twoCliques m) r) {v} = 0) ∧
        uniformFixation (twoCliques m) r = 0 ∧ temperatureFixation (twoCliques m) r = 0 := by
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hW : ∀ i j, 0 ≤ twoCliques m i j := fun i j => by
    unfold twoCliques
    split_ifs <;> norm_num
  have hpos : ∀ i, 0 < ∑ j, twoCliques m i j := fun i => by
    rw [sum_twoCliques (by omega)]
    exact hm1
  have ht : ∀ h, temperature (twoCliques m) h = 1 := fun h => by
    unfold temperature
    simp only [sum_twoCliques (by omega : 1 ≤ m), ← sum_div]
    have : ∑ i, twoCliques m i h = (m : ℝ) - 1 := by
      rw [← sum_twoCliques (by omega : 1 ≤ m) h]
      exact sum_congr rfl fun i _ => twoCliques_symm i h
    rw [this, div_self hm1.ne']
  have hzero : ∀ i j : Fin (2 * m), (i : ℕ) < m → m ≤ (j : ℕ) → ∀ k : ℕ,
      (twoCliques m ^ k) i j = 0 := by
    intro i j hi hj k
    induction k generalizing j with
    | zero =>
      have hij : i ≠ j := fun h => by rw [h] at hi; omega
      simp [hij]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun l _ => ?_
      by_cases hl : m ≤ (l : ℕ)
      · rw [ih l hl, zero_mul]
      · have : twoCliques m l j = 0 := by
          by_contra hne
          have := same_block_of_ne_zero hne
          omega
        rw [this, mul_zero]
  refine ⟨hW, hpos, ht, hzero, fun r hr => ?_⟩
  have hρ : ∀ v, fixationProbFrom (bdMatrix (twoCliques m) r) {v} = 0 := by
    intro v
    apply BdDbMoran.fixationProbFrom_eq_zero_of_closed (C := {S | S ⊆ block m v})
    · intro S hS u w huw
      have hw : twoCliques m u w ≠ 0 := by
        intro h0
        apply huw
        simp [bdWeight, h0]
      have hsame := same_block_of_ne_zero hw
      simp only [Set.mem_ofPred_eq] at hS ⊢
      unfold Domains.Biology.Ecology.DeathBirthMoran.replace
      split_ifs with hu
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · have hub := hS hu
          simp only [block, mem_filter, mem_univ, true_and] at hub ⊢
          exact hub.trans hsame
        · exact hS hx
      · exact (erase_subset _ _).trans hS
    · intro hU
      simp only [Set.mem_ofPred_eq] at hU
      by_cases hv : (v : ℕ) < m
      · have : (⟨m, by omega⟩ : Fin (2 * m)) ∈ block m v := hU (mem_univ _)
        simp [block, hv] at this
      · have : (⟨0, by omega⟩ : Fin (2 * m)) ∈ block m v := hU (mem_univ _)
        simp only [block, mem_filter, mem_univ, true_and] at this
        omega
    · intro x hx
      rw [mem_singleton.mp hx]
      simp [block]
  exact ⟨hρ, (fixation_of_const (by omega) hρ ht)⟩

end TwoCliques

/-! ### The star: algebra -/

section StarAlgebra

-- `(M + 1) (1 - x) x^{M + 2} < 1 - x^{M + 1}` for `0 < x < 1`.
private theorem geom_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (M : ℕ) :
    ((M : ℝ) + 1) * (1 - x) * x ^ (M + 2) < 1 - x ^ (M + 1) := by
  have hsum : ∑ _k ∈ range (M + 1), x ^ (M + 2) < ∑ k ∈ range (M + 1), x ^ k :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun k hk =>
      pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by simp only [mem_range] at hk; omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hg := mul_neg_geom_sum x (M + 1)
  push_cast at hsum
  have h1x : 0 < 1 - x := by linarith
  have := mul_lt_mul_of_pos_left hsum h1x
  calc ((M : ℝ) + 1) * (1 - x) * x ^ (M + 2) = (1 - x) * (((M : ℝ) + 1) * x ^ (M + 2)) := by ring
    _ < (1 - x) * ∑ k ∈ range (M + 1), x ^ k := this
    _ = 1 - x ^ (M + 1) := hg

-- The denominator `h_c h_l^{M + 2} - 1` of the star formula, for `h_c = x a / b` and
-- `h_l = x b / a`.
private theorem star_den {x a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (M : ℕ) :
    x * a / b * (x * b / a) ^ (M + 2) - 1 = -(1 - x ^ (M + 3) * (b / a) ^ (M + 1)) := by
  rw [div_pow, mul_pow, div_pow]
  field_simp
  ring

-- The uniform average of the star, as one fraction.
private theorem star_uniform_eq {x n D : ℝ} (hx : 0 < x) (hn : 0 < n) (hD : D ≠ 0) :
    (n * ((x * (n * x + 1) / (n + x) - 1) / -D) + (x * (n + x) / (n * x + 1) - 1) / -D) /
        (n + 1) =
      (1 - x) * ((n + x) * (n * x + 1) + x ^ 2 * (n - 1) ^ 2) / ((n + x) * (n * x + 1) * D) := by
  have h1 : n + x ≠ 0 := by positivity
  have h2 : n * x + 1 ≠ 0 := by positivity
  have h3 : n + 1 ≠ 0 := by positivity
  field_simp
  ring

-- The temperature average of the star, as one fraction.
private theorem star_temperature_eq {x n D : ℝ} (hx : 0 < x) (hn : 0 < n) (hD : D ≠ 0) :
    (n * ((x * (n + x) / (n * x + 1) - 1) / -D) + (x * (n * x + 1) / (n + x) - 1) / -D) /
        (n + 1) =
      n * (1 - x) * (1 + x) ^ 2 / ((n + x) * (n * x + 1) * D) := by
  have h1 : n + x ≠ 0 := by positivity
  have h2 : n * x + 1 ≠ 0 := by positivity
  have h3 : n + 1 ≠ 0 := by positivity
  field_simp
  ring

-- With `x = 1/r`, `n = M + 2`, `a = n + x` and `b = n x + 1`, the fixation probabilities of the
-- star from a leaf and from the centre are `(h_l - 1) / (h_c h_l^{n} - 1)` and
-- `(h_c - 1) / (h_c h_l^{n} - 1)` with `h_c = x a / b` and `h_l = x b / a`. The uniform average
-- exceeds `(1 - x) / (1 - x^{n + 1})`, and the temperature average is below it.
private theorem star_ineq {x : ℝ} (M : ℕ) (hx0 : 0 < x) (hx1 : x < 1) :
    let n : ℝ := M + 2
    (1 - x) / (1 - x ^ (M + 3)) <
        (n * ((x * (n * x + 1) / (n + x) - 1) /
            (x * (n + x) / (n * x + 1) * (x * (n * x + 1) / (n + x)) ^ (M + 2) - 1)) +
          (x * (n + x) / (n * x + 1) - 1) /
            (x * (n + x) / (n * x + 1) * (x * (n * x + 1) / (n + x)) ^ (M + 2) - 1)) / (n + 1) ∧
      (n * ((x * (n + x) / (n * x + 1) - 1) /
            (x * (n + x) / (n * x + 1) * (x * (n * x + 1) / (n + x)) ^ (M + 2) - 1)) +
          (x * (n * x + 1) / (n + x) - 1) /
            (x * (n + x) / (n * x + 1) * (x * (n * x + 1) / (n + x)) ^ (M + 2) - 1)) / (n + 1) <
        (1 - x) / (1 - x ^ (M + 3)) := by
  intro n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hn2 : (2 : ℝ) ≤ n := by simp only [n]; linarith
  have hapos : 0 < n + x := by linarith
  have hbpos : 0 < n * x + 1 := by positivity
  have hba : n * x + 1 ≤ n + x := by nlinarith
  have hq0 : 0 < (n * x + 1) / (n + x) := div_pos hbpos hapos
  have hq1 : (n * x + 1) / (n + x) ≤ 1 := (div_le_one hapos).mpr hba
  set P := x ^ (M + 3) with hP
  set Q := ((n * x + 1) / (n + x)) ^ (M + 1) with hQ
  have hP0 : 0 < P := pow_pos hx0 _
  have hP1 : P < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hQ0 : 0 < Q := pow_pos hq0 _
  have hQ1 : Q ≤ 1 := pow_le_one₀ hq0.le hq1
  set D := 1 - P * Q with hD
  have hPQ : P * Q ≤ P := mul_le_of_le_one_right hP0.le hQ1
  have hDpos : 0 < D := by linarith
  have hDge : 1 - P ≤ D := by linarith
  rw [star_den hapos.ne' hbpos.ne' M]
  have h1x : 0 < 1 - x := by linarith
  have h1P : 0 < 1 - P := by linarith
  have habD : 0 < (n + x) * (n * x + 1) * D := by positivity
  have hn1 : 0 < (n - 1) ^ 2 := by nlinarith
  constructor
  · -- uniform initialization
    rw [star_uniform_eq hx0 (by linarith) hDpos.ne', div_lt_div_iff₀ h1P habD]
    -- Bernoulli: `(n + x) (1 - Q) ≤ (n - 1)^2 (1 - x)`
    have hbern := one_add_mul_le_pow (a := (n * x + 1) / (n + x) - 1) (by linarith) (M + 1)
    rw [add_sub_cancel] at hbern
    have hQ' : (n + x) * (1 - Q) ≤ (n - 1) ^ 2 * (1 - x) := by
      have h1 : 1 - Q ≤ ((M : ℝ) + 1) * (1 - (n * x + 1) / (n + x)) := by
        push_cast at hbern
        linarith
      have h2 : (n + x) * (((M : ℝ) + 1) * (1 - (n * x + 1) / (n + x))) =
          (n - 1) ^ 2 * (1 - x) := by
        field_simp
        simp only [n]
        ring
      calc (n + x) * (1 - Q) ≤ (n + x) * (((M : ℝ) + 1) * (1 - (n * x + 1) / (n + x))) :=
            mul_le_mul_of_nonneg_left h1 hapos.le
        _ = (n - 1) ^ 2 * (1 - x) := h2
    -- the geometric comparison: `b x^{M + 1} (1 - x) < 1 - P`
    have hgeo : (n * x + 1) * x ^ (M + 1) * (1 - x) < 1 - P := by
      have h := geom_bound hx0 hx1 M
      have e : 1 - P - (n * x + 1) * x ^ (M + 1) * (1 - x) =
          (1 - x ^ (M + 1)) - ((M : ℝ) + 1) * (1 - x) * x ^ (M + 2) := by
        simp only [hP, n]
        ring
      linarith
    have hxM : 0 < x ^ (M + 1) := pow_pos hx0 _
    have key1 : (n + x) * (n * x + 1) * x ^ (M + 1) * (1 - Q) ≤
        (n * x + 1) * x ^ (M + 1) * ((n - 1) ^ 2 * (1 - x)) := by
      have := mul_le_mul_of_nonneg_left hQ' (mul_nonneg hbpos.le hxM.le)
      calc (n + x) * (n * x + 1) * x ^ (M + 1) * (1 - Q) =
            (n * x + 1) * x ^ (M + 1) * ((n + x) * (1 - Q)) := by ring
        _ ≤ _ := this
    have key2 : (n * x + 1) * x ^ (M + 1) * ((n - 1) ^ 2 * (1 - x)) < (n - 1) ^ 2 * (1 - P) := by
      have := mul_lt_mul_of_pos_left hgeo hn1
      calc (n * x + 1) * x ^ (M + 1) * ((n - 1) ^ 2 * (1 - x)) =
            (n - 1) ^ 2 * ((n * x + 1) * x ^ (M + 1) * (1 - x)) := by ring
        _ < _ := this
    have key : (n + x) * (n * x + 1) * D <
        ((n + x) * (n * x + 1) + x ^ 2 * (n - 1) ^ 2) * (1 - P) := by
      have hx2 : 0 < x ^ 2 := by positivity
      have e : ((n + x) * (n * x + 1) + x ^ 2 * (n - 1) ^ 2) * (1 - P) -
          (n + x) * (n * x + 1) * D = x ^ 2 * ((n - 1) ^ 2 * (1 - P) -
            (n + x) * (n * x + 1) * x ^ (M + 1) * (1 - Q)) := by
        simp only [hD, hP]
        ring
      have h3 : 0 < (n - 1) ^ 2 * (1 - P) - (n + x) * (n * x + 1) * x ^ (M + 1) * (1 - Q) := by
        linarith
      have := mul_pos hx2 h3
      linarith
    calc (1 - x) * ((n + x) * (n * x + 1) * D) <
          (1 - x) * (((n + x) * (n * x + 1) + x ^ 2 * (n - 1) ^ 2) * (1 - P)) :=
          mul_lt_mul_of_pos_left key h1x
      _ = (1 - x) * ((n + x) * (n * x + 1) + x ^ 2 * (n - 1) ^ 2) * (1 - P) := by ring
  · -- temperature initialization
    rw [star_temperature_eq hx0 (by linarith) hDpos.ne', div_lt_div_iff₀ habD h1P]
    have hab2 : (n + x) * (n * x + 1) = n * (1 + x) ^ 2 + x * (n - 1) ^ 2 := by ring
    have hpos2 : 0 < x * (n - 1) ^ 2 * (1 - P) := by positivity
    have key : n * (1 + x) ^ 2 * (1 - P) < (n + x) * (n * x + 1) * D := by
      have h1 : (n + x) * (n * x + 1) * (1 - P) ≤ (n + x) * (n * x + 1) * D :=
        mul_le_mul_of_nonneg_left hDge (by positivity)
      have e : (n + x) * (n * x + 1) * (1 - P) =
          n * (1 + x) ^ 2 * (1 - P) + x * (n - 1) ^ 2 * (1 - P) := by rw [hab2]; ring
      linarith
    calc n * (1 - x) * (1 + x) ^ 2 * (1 - P) = (1 - x) * (n * (1 + x) ^ 2 * (1 - P)) := by ring
      _ < (1 - x) * ((n + x) * (n * x + 1) * D) := mul_lt_mul_of_pos_left key h1x

end StarAlgebra

/-! ### The star -/

section Star

-- The unit weights of the edges of the star `S_N`: the centre, the vertex `0`, is joined to every
-- other vertex, and there are no other edges.
def starWeights (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i ≠ j ∧ ((i : ℕ) = 0 ∨ (j : ℕ) = 0) then 1 else 0

private theorem starWeights_eq (n : ℕ) :
    starWeights (n + 2) = (SimpleGraph.starGraph (0 : Fin (n + 2))).adjMatrix ℝ := by
  ext i j
  simp only [starWeights, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, ne_eq,
    Fin.ext_iff, Fin.val_zero]

-- The row sums of the adjacency matrix are the degrees.
private theorem sum_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ∑ l, G.adjMatrix ℝ u l = G.degree u := by
  simp [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter]

private theorem star_degree_ne_zero (n : ℕ) (v : Fin (n + 2)) :
    (SimpleGraph.starGraph (0 : Fin (n + 2))).degree v ≠ 0 := by
  by_cases hv : v = 0
  · subst hv
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    omega
  · rw [SimpleGraph.degree_starGraph_of_ne_center hv]
    omega

-- On the star, the fixation probabilities of `bdMatrix` are those of the birth-death Moran process
-- of `BirthDeathMoran` on `SimpleGraph.starGraph`.
theorem fixationProbFrom_starWeights (n : ℕ) (r : ℝ) (S : Finset (Fin (n + 2))) :
    fixationProbFrom (bdMatrix (starWeights (n + 2)) r) S =
      BirthDeathMoran.fixationProbFrom (SimpleGraph.starGraph (0 : Fin (n + 2))) (fun _ => r)
        (fun _ => 1) S := by
  rw [starWeights_eq,
    ← BdDbMoran.birthDeath_transitionMatrix_eq_bdMatrix _ (star_degree_ne_zero n) r]
  rfl

-- On the star, `ρ(S_N, r, U)` is the fixation probability of `BirthDeathMoran` on
-- `SimpleGraph.starGraph`.
theorem uniformFixation_starWeights (n : ℕ) (r : ℝ) :
    uniformFixation (starWeights (n + 2)) r =
      BirthDeathMoran.fixationProb (SimpleGraph.starGraph (0 : Fin (n + 2))) (fun _ => r)
        (fun _ => 1) := by
  simp only [uniformFixation, BirthDeathMoran.fixationProb, fixationProbFrom_starWeights,
    Fintype.card_fin]

private theorem sum_starWeights (n : ℕ) (i : Fin (n + 2)) :
    ∑ j, starWeights (n + 2) i j = (SimpleGraph.starGraph (0 : Fin (n + 2))).degree i := by
  rw [starWeights_eq, sum_adjMatrix]

private theorem sum_starWeights_zero (n : ℕ) : ∑ j, starWeights (n + 2) 0 j = (n : ℝ) + 1 := by
  rw [sum_starWeights, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  push_cast
  ring

private theorem sum_starWeights_of_ne (n : ℕ) {i : Fin (n + 2)} (hi : i ≠ 0) :
    ∑ j, starWeights (n + 2) i j = 1 := by
  rw [sum_starWeights, SimpleGraph.degree_starGraph_of_ne_center hi]
  norm_num

private theorem temperature_star_zero (n : ℕ) :
    temperature (starWeights (n + 2)) 0 = (n : ℝ) + 1 := by
  unfold temperature
  have h : ∀ i : Fin (n + 2), starWeights (n + 2) i 0 / ∑ j, starWeights (n + 2) i j =
      if (0 : Fin (n + 2)) = i then 0 else 1 := fun i => by
    by_cases hi : i = 0
    · subst hi
      simp [starWeights]
    · rw [sum_starWeights_of_ne n hi]
      have h0i : ¬ (0 : Fin (n + 2)) = i := Ne.symm hi
      have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [starWeights, h0i, ↓reduceIte, ne_eq, hi, not_false_eq_true, hi', Fin.val_zero,
        or_true, and_self, div_one]
  rw [sum_congr rfl fun i _ => h i, sum_ite_eq_zero_else_one]
  push_cast
  ring

private theorem temperature_star_of_ne (n : ℕ) {v : Fin (n + 2)} (hv : v ≠ 0) :
    temperature (starWeights (n + 2)) v = 1 / ((n : ℝ) + 1) := by
  unfold temperature
  rw [sum_eq_single (0 : Fin (n + 2))]
  · rw [sum_starWeights_zero]
    simp [starWeights, Ne.symm hv]
  · intro i _ hi
    have : starWeights (n + 2) i v = 0 := by
      simp only [starWeights]
      split_ifs with h
      · exfalso
        rcases h.2 with h | h
        · exact hi (Fin.ext h)
        · exact hv (Fin.ext h)
      · rfl
    rw [this, zero_div]
  · intro h
    exact absurd (mem_univ _) h

-- `h_c` and `h_l` for `N = M + 3`, with `x = 1/r` and `n = M + 2`.
private theorem hCentre_eq {r : ℝ} (hr : 0 < r) (M : ℕ) :
    StarGraphMoran.hCentre r (M + 3) =
      r⁻¹ * (((M : ℝ) + 2) + r⁻¹) / (((M : ℝ) + 2) * r⁻¹ + 1) := by
  unfold StarGraphMoran.hCentre
  have e : ((M + 3 : ℕ) : ℝ) - 1 = (M : ℝ) + 2 := by push_cast; ring
  rw [e]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : r * ((M : ℝ) + 2) + r ^ 2 ≠ 0 := by positivity
  have h2 : ((M : ℝ) + 2) * r⁻¹ + 1 ≠ 0 := by positivity
  field_simp

private theorem hLeaf_eq {r : ℝ} (hr : 0 < r) (M : ℕ) :
    StarGraphMoran.hLeaf r (M + 3) =
      r⁻¹ * (((M : ℝ) + 2) * r⁻¹ + 1) / (((M : ℝ) + 2) + r⁻¹) := by
  unfold StarGraphMoran.hLeaf
  have e : ((M + 3 : ℕ) : ℝ) - 1 = (M : ℝ) + 2 := by push_cast; ring
  rw [e]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : r ^ 2 * ((M : ℝ) + 2) + r ≠ 0 := by positivity
  have h2 : ((M : ℝ) + 2) + r⁻¹ ≠ 0 := by positivity
  field_simp

-- The fixation probabilities of the star with `M + 3` vertices under the two initialization
-- schemes, in terms of the leaf and centre values `ρ_l` and `ρ_c`.
private theorem star_fixation_eq (M : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    let x := r⁻¹
    let n : ℝ := M + 2
    let E := x * (n + x) / (n * x + 1) * (x * (n * x + 1) / (n + x)) ^ (M + 2) - 1
    let ρl := (x * (n * x + 1) / (n + x) - 1) / E
    let ρc := (x * (n + x) / (n * x + 1) - 1) / E
    uniformFixation (starWeights (M + 3)) r = (n * ρl + ρc) / (n + 1) ∧
      temperatureFixation (starWeights (M + 3)) r = (n * ρc + ρl) / (n + 1) := by
  intro x n E ρl ρc
  obtain ⟨-, hleaf, hcentre, -⟩ :=
    (StarGraphMoran.fixationProb_starGraph (V := Fin (M + 3)) 0 hr).2.1 hr1
  simp only [Fintype.card_fin, show M + 3 - 1 = M + 2 from rfl, hCentre_eq hr,
    hLeaf_eq hr] at hleaf hcentre
  have hρ : ∀ v : Fin (M + 3), v ≠ 0 → fixationProbFrom (bdMatrix (starWeights (M + 3)) r) {v} =
      ρl := fun v hv => by
    rw [fixationProbFrom_starWeights (M + 1)]
    exact hleaf v hv
  have hρ0 : fixationProbFrom (bdMatrix (starWeights (M + 3)) r) {0} = ρc := by
    rw [fixationProbFrom_starWeights (M + 1)]
    exact hcentre
  have hn1 : n + 1 ≠ 0 := by simp only [n]; positivity
  have hn0 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
  constructor
  · simp only [uniformFixation, Fin.sum_univ_succ, hρ0, hρ _ (Fin.succ_ne_zero _),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [n]
    field_simp
    ring
  · simp only [temperatureFixation, Fin.sum_univ_succ, hρ0, hρ _ (Fin.succ_ne_zero _),
      temperature_star_zero (M + 1), temperature_star_of_ne (M + 1) (Fin.succ_ne_zero _),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [n]
    field_simp
    ring

-- The temperature average of the star with `M + 3` vertices is at most `2 (1 + x)^2 / (x N)`.
private theorem temperatureFixation_star_le (M : ℕ) {r : ℝ} (hr : 1 < r) :
    0 ≤ temperatureFixation (starWeights (M + 3)) r ∧
      temperatureFixation (starWeights (M + 3)) r ≤
        2 * (1 + r⁻¹) ^ 2 / r⁻¹ / ((M + 3 : ℕ) : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have hx1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  set x := r⁻¹ with hx
  rw [(star_fixation_eq M hr0 hr.ne').2]
  set n : ℝ := M + 2 with hn
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; linarith
  have hapos : 0 < n + x := by linarith
  have hbpos : 0 < n * x + 1 := by positivity
  have hba : n * x + 1 ≤ n + x := by nlinarith
  have hq0 : 0 < (n * x + 1) / (n + x) := div_pos hbpos hapos
  have hq1 : (n * x + 1) / (n + x) ≤ 1 := (div_le_one hapos).mpr hba
  set P := x ^ (M + 3) with hP
  set Q := ((n * x + 1) / (n + x)) ^ (M + 1) with hQ
  have hP0 : 0 < P := pow_pos hx0 _
  have hPx : P ≤ x := by
    rw [hP]
    calc x ^ (M + 3) ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
      _ = x := pow_one x
  have hQ1 : Q ≤ 1 := pow_le_one₀ hq0.le hq1
  set D := 1 - P * Q with hD
  have hPQ : P * Q ≤ P := mul_le_of_le_one_right hP0.le hQ1
  have hDge : 1 - x ≤ D := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hDpos : 0 < D := by linarith
  rw [star_den hapos.ne' hbpos.ne' M, star_temperature_eq hx0 (by linarith) hDpos.ne']
  have hN : ((M + 3 : ℕ) : ℝ) = n + 1 := by push_cast; rw [hn]; ring
  rw [hN]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `(n + x) (n x + 1) D ≥ n^2 x (1 - x)` and `n + 1 ≤ 2 n`
    have h1 : n * n * x * (1 - x) ≤ (n + x) * (n * x + 1) * D := by
      have e1 : n * n * x ≤ (n + x) * (n * x + 1) := by nlinarith
      calc n * n * x * (1 - x) ≤ (n + x) * (n * x + 1) * (1 - x) :=
            mul_le_mul_of_nonneg_right e1 h1x.le
        _ ≤ (n + x) * (n * x + 1) * D := mul_le_mul_of_nonneg_left hDge (by positivity)
    have h2 : n + 1 ≤ 2 * n := by linarith
    have hx2 : 0 < (1 + x) ^ 2 := by positivity
    calc n * (1 - x) * (1 + x) ^ 2 * (n + 1) ≤ n * (1 - x) * (1 + x) ^ 2 * (2 * n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (1 + x) ^ 2 / x * (n * n * x * (1 - x)) := by field_simp
      _ ≤ 2 * (1 + x) ^ 2 / x * ((n + x) * (n * x + 1) * D) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Stars with at least three vertices are uniform amplifiers but not temperature amplifiers.**
For $N$ vertices, let $S_N$ be the star, whose centre is joined to each of the other $N - 1$
vertices, the leaves, with unit weights and no self-loops (`starWeights N`).

* For $N \ge 3$, the centre has temperature $N - 1$ and every leaf temperature $1 / (N - 1)$.
* For $N \ge 3$, $S_N$ is a uniform amplifier: $\rho(S_N, r, U) > (1 - 1/r) / (1 - 1/r^N)$ for
  every $r > 1$.
* For $N \ge 3$ and every $r > 1$, $\rho(S_N, r, T) < (1 - 1/r) / (1 - 1/r^N)$, so $S_N$ is not a
  temperature amplifier.
* For every fixed $r > 1$, $\rho(S_N, r, U) \to 1 - 1/r^2$ and $\rho(S_N, r, T) \to 0$ as
  $N \to \infty$.
* $S_2$ is the complete graph $K_2$, which is not a uniform amplifier.

Source's version: Pavlogiannis, Tkadlec, Chatterjee and Nowak state that
$\rho(S_N, r, U) \to 1 - 1/r^2 > 1 - 1/r$ as $N \to \infty$, so that the stars are uniform
amplifiers, and that they are not temperature amplifiers, since $\rho(S_N, r, T) \to 0$ (Methods,
"Amplifiers"). The comparisons with the complete graph for every $N \ge 3$ and every $r > 1$, the
temperatures and the case $S_2 = K_2$ are derived here.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily
strong amplifiers of natural selection using evolutionary graph theory", Commun. Biol. 1 (2018) 71
(the version read: the copy in PubMed Central), Methods, "Amplifiers". -/
theorem star_fixation :
    (∀ N : ℕ, 3 ≤ N →
      (∀ v : Fin N, (v : ℕ) = 0 → temperature (starWeights N) v = (N : ℝ) - 1) ∧
      (∀ v : Fin N, (v : ℕ) ≠ 0 → temperature (starWeights N) v = 1 / ((N : ℝ) - 1)) ∧
      IsUniformAmplifier (starWeights N) ∧
      (∀ r : ℝ, 1 < r → temperatureFixation (starWeights N) r < moranFixation r N) ∧
      ¬ IsTemperatureAmplifier (starWeights N)) ∧
    (∀ r : ℝ, 1 < r →
      Tendsto (fun N => uniformFixation (starWeights N) r) atTop (𝓝 (1 - 1 / r ^ 2)) ∧
      Tendsto (fun N => temperatureFixation (starWeights N) r) atTop (𝓝 0)) ∧
    starWeights 2 = completeWeights 2 ∧ ¬ IsUniformAmplifier (starWeights 2) := by
  refine ⟨fun N hN => ?_, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    have hcast : ((M + 3 : ℕ) : ℝ) - 1 = (M : ℝ) + 2 := by push_cast; ring
    have hcomp : ∀ r : ℝ, 1 < r →
        moranFixation r (M + 3) < uniformFixation (starWeights (M + 3)) r ∧
          temperatureFixation (starWeights (M + 3)) r < moranFixation r (M + 3) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      obtain ⟨hU, hT⟩ := star_fixation_eq M hr0 hr.ne'
      have h := star_ineq M (inv_pos.mpr hr0) (inv_lt_one_of_one_lt₀ hr)
      simp only at h hU hT
      rw [hU, hT]
      exact h
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun r hr => (hcomp r hr).1,
      fun r hr => (hcomp r hr).2, fun hamp => ?_⟩
    · have hv0 : v = 0 := Fin.ext hv
      subst hv0
      have h := temperature_star_zero (M + 1)
      rw [hcast]
      push_cast at h ⊢
      rw [h]
      ring
    · have h := temperature_star_of_ne (M + 1) (v := v) (fun h => hv (by rw [h]; rfl))
      rw [hcast]
      push_cast at h ⊢
      rw [h]
      ring_nf
    · have := hamp 2 one_lt_two
      have h2 := (hcomp 2 one_lt_two).2
      linarith
  · have hr0 : 0 < r := by linarith
    constructor
    · -- the uniform limit, from the star formula
      have hmain := ((StarGraphMoran.fixationProb_starGraph (V := Fin 1) 0 hr0).2.2.2.2.1 hr).2.2.1
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr hmain
      rw [← tendsto_add_atTop_iff_nat 2]
      have e : (1 : ℝ) - r⁻¹ ^ 2 = 1 - 1 / r ^ 2 := by rw [inv_pow, one_div]
      rw [← e]
      refine hshift.congr fun n => ?_
      rw [uniformFixation_starWeights]
    · -- the temperature limit, by comparison with `2 (1 + x)^2 / (x N)`
      rw [← tendsto_add_atTop_iff_nat 3]
      have hupper := (tendsto_const_div_atTop_nhds_zero_nat (2 * (1 + r⁻¹) ^ 2 / r⁻¹)).comp
        (tendsto_add_atTop_nat 3)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun M => (temperatureFixation_star_le M hr).1) (fun M => ?_)
      exact (temperatureFixation_star_le M hr).2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [starWeights, completeWeights]
  · intro hamp
    have h := hamp 2 one_lt_two
    have hK := ((complete_fixation two_pos (by norm_num)).1 2 le_rfl).2.2.1
    have hS : starWeights 2 = completeWeights 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [starWeights, completeWeights]
    rw [hS, hK] at h
    exact lt_irrefl _ h

end Star

end Domains.Biology.Ecology.AmplifierInitialization
