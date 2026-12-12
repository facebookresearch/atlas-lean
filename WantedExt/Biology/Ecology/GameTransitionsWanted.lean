/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Critical benefit-to-cost ratio with game transitions

Each vertex of a finite simple graph `G` holds a player that cooperates or defects, and every edge
carries a game state in a finite type `ι`. In the game `i` a cooperator pays `c` to give the
player across the edge the benefit `b i`. In each time step every player plays the game of each of
its edges with that neighbour, accumulates the payoff `π`, and has fitness `1 - δ + δ π`; then
one strategy update by death–birth, birth–death or pairwise-comparison updating takes place, and
the game of every edge moves from `i` to `j` with probability `p_ij(s)`, where `s` is the number of
cooperators at the two ends of the edge before the update ("global" game transitions). Su,
McAvoy, Wang and Nowak find that on a `k`-regular graph with `N ≫ k`, under weak selection, the
fixation probability `ρ_C` of a single cooperator exceeds the fixation probability `ρ_D` of a
single defector if and only if

* `b₁ / c > k - ∑_{i ≠ 1} ξ_i (b₁ - b_i) / c` with `ξ_i = (k - 1)/2 · u_i(1) - (k + 1)/2 · u_i(2)`,
  under death–birth updating, and
* `∑_{i ≠ 1} ξ_i (b₁ - b_i) / c > 1` with `ξ_i = (u_i(1) - u_i(2)) / 2`, under birth–death and
  pairwise-comparison updating,

where game `1` is the most valuable one and `u(s)` is the stationary distribution of the game
transitions after `s` cooperators. Their derivation (SI Appendix, Section SI.3.2) lets the games
of each edge reach `u(s)` between strategy changes, which happen `N / 2` times more slowly, and
applies the sigma rule of a large random regular graph to the resulting effective game; nothing is
proved here.

## Main definitions

* `State`, `payoff`, `UpdateRule`, `transitionMatrix`: the model.
* `absorptionProb`, `coopFixationProb`, `defectFixationProb`: the fixation probabilities.
* `HasSingleAperiodicRecurrenceClass`: the hypothesis on the game transitions.
* `WeakSelectionOnLargeRegularGraphs`: a comparison of the fixation probabilities that holds for
  all small `δ > 0` on all large connected `k`-regular graphs.

## Main statements

* `critical_benefit_to_cost_ratio`: **Eqs. 4, 5, A.1 and A.2 of Su, McAvoy, Wang and Nowak**.

## Implementation notes

* A state is the set `S` of cooperators together with a game for every unordered pair of vertices
  (`Sym2 V → ι`); only the games of the edges of `G` are played and move, and the games of the
  other pairs never change.
* The number of cooperators at the ends of an edge is read in `Fin 3`; it is at most `2`, so the
  cast from `ℕ` is exact.
* "`N ≫ k`" is read as a limit: the comparison holds on every connected `k`-regular graph with at
  least `N₀` vertices, for some `N₀`. "Under weak selection" is read as "for all sufficiently
  small `δ > 0`", for each such graph. The "if and only if" of the source is stated as two
  implications with strict inequalities. On a disconnected graph neither strategy can take over
  from a single player, and the source's graphs are connected.
* Under their hypothesis on the game transitions the source finds the outcome independent of the
  initial games (Appendix A, SI Appendix, Section SI.2), so the comparison is asked for whatever
  the initial games of the two invasions.
* The source's hypothesis that the chain with matrix `P(s)` has a single recurrence class whose
  states are aperiodic is stated as `HasSingleAperiodicRecurrenceClass`: some state `j` is
  reached with positive probability in exactly `m` steps from every state, for some `m`. For a
  stochastic matrix on a finite set the two agree. If `(Qᵐ) i j > 0` for all `i`, then `j` is
  reachable from every state, so every recurrence class contains `j`, and `(Qᵐ) j j > 0` and
  `(Qᵐ⁺¹) j j > 0` make `j` aperiodic. Conversely, every state reaches the recurrence class, inside
  which `j` is reached in exactly `t` steps from every state for all large `t`.
* `absorptionProb M T σ` is a limit of the probabilities that the cooperators occupy exactly `T`
  after `t` steps. For `T = univ` and `T = ∅`, no step of the model leaves the states with
  cooperator set `T` (every update copies a strategy already present), so these probabilities
  increase with `t` and the limit is the probability of fixation in `T`.

## References

* Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game transitions",
  arXiv:1905.10269v2, the version read, <https://arxiv.org/abs/1905.10269v2>: Section 2 (the
  model), Section 3 (Eqs. 1, 2, 4 and 5), Appendix A (Eqs. A.1–A.4) and SI Appendix, Sections
  SI.1.1, SI.2, SI.3.1 and SI.3.2. Published in Proc. Natl. Acad. Sci. USA 116(51) (2019)
  25398–25404, <https://doi.org/10.1073/pnas.1908936116>, whose sections are unnumbered.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.GameTransitionsWanted

open Finset Filter Topology Matrix
open Domains.Biology.Ecology.DeathBirthMoran (replace)

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A state of the game-transition model**: the set `S` of cooperators, and the game `g e` of
each unordered pair `e` of vertices. Only the games of the edges of the graph are played; those of
the other pairs play no role.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 (players on the nodes, a possibly
different game in each interaction) and Section 3.3 (games `1` to `n`). The source does not state
this form; it attaches games to the edges only. -/
abbrev State (V ι : Type*) : Type _ := Finset V × (Sym2 V → ι)

/-- The number `s ∈ {0, 1, 2}` of cooperators at the ends of the pair `e` when `S` is the set of
cooperators, as an element of `Fin 3`. The count is at most `2`, so the cast is exact.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3.3 (`s ∈ {0, 1, 2}`). The source does not
state this form; it reads `s` as a number. -/
def coopCount (S : Finset V) (e : Sym2 V) : Fin 3 :=
  Fin.ofNat 3 (S.filter (· ∈ e)).card

/-- **Accumulated payoff with a donation game on every edge.** In the state `σ = (S, g)`, the
player at `v` plays the game `g s(v, w)` with each neighbour `w` in the graph `G`: it receives
`b (g s(v, w))` if `w` cooperates, and pays `c` if `v` cooperates. So
`π_σ(v) = ∑_{w ~ v} (b (g s(v, w)) [w ∈ S] - c [v ∈ S])`; the game `i` has `R_i = b i - c`,
`S_i = -c`, `T_i = b i` and `P_i = 0`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 and Section 3.3. -/
def payoff (G : SimpleGraph V) [DecidableRel G.Adj] (b : ι → ℝ) (c : ℝ) (σ : State V ι)
    (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v,
    ((if w ∈ σ.1 then b (σ.2 s(v, w)) else 0) - if v ∈ σ.1 then c else 0)

/-- The fitness `1 - δ + δ π_σ(v)` of the player at `v` in the state `σ` at selection intensity
`δ`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2. -/
def fitness (G : SimpleGraph V) [DecidableRel G.Adj] (b : ι → ℝ) (c δ : ℝ) (σ : State V ι)
    (v : V) : ℝ :=
  1 - δ + δ * payoff G b c σ v

/-- The probability that the games move from `g` to `g'` in one step when `S` is the set of
cooperators: the game of each edge `e` of `G` moves from `g e` to `g' e` with probability
`P s (g e) (g' e)`, where `s` is the number of cooperators at the ends of `e`, independently over
the edges; the games of the other pairs stay.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 (the games update after each strategy update,
from the previous games and the actions taken in them) and Section 3.3 (the probabilities
`p_ij(s)`, every edge updating in every step). The source does not state the joint law of the
edges' moves; their independence is this formalization's reading. -/
def gameStep (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 3 → Matrix ι ι ℝ) (S : Finset V)
    (g g' : Sym2 V → ι) : ℝ :=
  (∏ e ∈ G.edgeFinset, P (coopCount S e) (g e) (g' e)) *
    if ∀ e ∉ G.edgeFinset, g' e = g e then 1 else 0

/-- **The strategy update rules** of Su, McAvoy, Wang and Nowak.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 (death–birth updating) and Section 3.1
(birth–death and pairwise-comparison updating). -/
inductive UpdateRule
  /-- A uniformly random player dies, and a neighbour, chosen with probability proportional to
  fitness, places its offspring (its strategy) on the vacant vertex. -/
  | deathBirth
  /-- A player, chosen with probability proportional to fitness, places its offspring on a
  uniformly random neighbour. -/
  | birthDeath
  /-- A uniformly random player `v` picks a uniformly random neighbour `u` and adopts its strategy
  with probability `1 / (1 + exp (-δ (π(u) - π(v))))`. -/
  | pairwiseComparison
  deriving DecidableEq

/-- The probability that the set of cooperators becomes `S'` in one strategy update from the state
`σ`, under the update rule `rule` at selection intensity `δ`. `replace S u v` is the set of
cooperators after the strategy of `u` is copied to `v`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 (death–birth updating) and Section 3.1
(birth–death and pairwise-comparison updating). -/
noncomputable def strategyStep (G : SimpleGraph V) [DecidableRel G.Adj] (b : ι → ℝ) (c δ : ℝ) :
    UpdateRule → State V ι → Finset V → ℝ
  | .deathBirth, σ, S' =>
      ∑ v, (Fintype.card V : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v,
        fitness G b c δ σ u / (∑ w ∈ G.neighborFinset v, fitness G b c δ σ w) *
          if replace σ.1 u v = S' then 1 else 0
  | .birthDeath, σ, S' =>
      ∑ u, fitness G b c δ σ u / (∑ w, fitness G b c δ σ w) *
        ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ * if replace σ.1 u v = S' then 1 else 0
  | .pairwiseComparison, σ, S' =>
      ∑ v, (Fintype.card V : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v, (G.degree v : ℝ)⁻¹ *
        ((1 + Real.exp (-(δ * (payoff G b c σ u - payoff G b c σ v))))⁻¹ *
            (if replace σ.1 u v = S' then 1 else 0) +
          (1 - (1 + Real.exp (-(δ * (payoff G b c σ u - payoff G b c σ v))))⁻¹) *
            if σ.1 = S' then 1 else 0)

/-- **Transition matrix of evolutionary dynamics with global game transitions** (Su, McAvoy, Wang
and Nowak 2019). A state `σ = (S, g)` is the set `S` of cooperators on the vertices of the finite
simple graph `G` and the game `g e ∈ ι` of each edge `e`. In one step every player plays the game
of each of its edges with that neighbour and accumulates the payoff `payoff G b c σ`, with fitness
`1 - δ + δ π`. Then:

* the strategies are updated once by `rule`: under death–birth updating a uniformly random `v`
  takes the strategy of a neighbour `u` chosen with probability `f(u) / ∑_{w ~ v} f(w)`; under
  birth–death updating a `u` chosen with probability `f(u) / ∑_w f(w)` gives its strategy to a
  uniformly random neighbour; under pairwise-comparison updating a uniformly random `v` adopts the
  strategy of a uniformly random neighbour `u` with probability
  `1 / (1 + exp (-δ (π(u) - π(v))))`;
* independently, the game of each edge `e` moves from `i = g e` to `j` with probability
  `P s i j`, where `s` is the number of cooperators at the ends of `e` before the update; the
  games of the other pairs of vertices stay.

The entry at `(σ, σ')` is the product of the probability that the set of cooperators becomes
`σ'.1` and the probability that the games become `σ'.2`. The formula is defined for all real
parameters, with Lean's convention `x / 0 = 0`; for `0 < δ` small enough, a graph without isolated
vertices and row-stochastic matrices `P s` its entries are the probabilities of the source's
process.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 2 (the model and death–birth updating),
Section 3.1 (birth–death and pairwise-comparison updating) and Section 3.3 (global transitions
among `n` games). The source does not state the joint law of one step; here, given the state, the
strategy update and the moves of the edges' games are independent. -/
noncomputable def transitionMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (b : ι → ℝ) (c : ℝ)
    (P : Fin 3 → Matrix ι ι ℝ) (rule : UpdateRule) (δ : ℝ) : Matrix (State V ι) (State V ι) ℝ :=
  Matrix.of fun σ σ' => strategyStep G b c δ rule σ σ'.1 * gameStep G P σ.1 σ.2 σ'.2

/-- **Absorption probability in a strategy profile.** For a real matrix `M` indexed by the states
and a set `T` of vertices, `absorptionProb M T σ` is the limit as `t → ∞` of the probability
`∑_{σ' : σ'.1 = T} Mᵗ(σ, σ')` that after `t` steps from `σ` the set of cooperators is `T`;
`limUnder` gives an unspecified value where the limit does not exist. With `T = univ` (all
cooperate) or `T = ∅` (all defect) it is the fixation probability used by
`coopFixationProb` and `defectFixationProb`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3, first paragraph (fixation in all-cooperation
or all-defection). The source does not state this form; it speaks of the probability that the
population reaches that monomorphic state. -/
noncomputable def absorptionProb (M : Matrix (State V ι) (State V ι) ℝ) (T : Finset V)
    (σ : State V ι) : ℝ :=
  limUnder atTop fun t : ℕ => ∑ σ' ∈ univ.filter (fun σ' : State V ι => σ'.1 = T), (M ^ t) σ σ'

/-- **Fixation probability `ρ_C` of a single cooperator.** The average over the vertices `v` of
the probability that the cooperators take over the whole graph from the state in which `v` is the
only cooperator and the games are `g₀`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3, first paragraph. The source does not fix
the initial games here; they are the argument `g₀`. -/
noncomputable def coopFixationProb (M : Matrix (State V ι) (State V ι) ℝ) (g₀ : Sym2 V → ι) :
    ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, absorptionProb M univ ({v}, g₀)

/-- **Fixation probability `ρ_D` of a single defector.** The average over the vertices `v` of
the probability that the defectors take over the whole graph from the state in which `v` is the
only defector and the games are `g₀`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3, first paragraph. The source does not fix
the initial games here; they are the argument `g₀`. -/
noncomputable def defectFixationProb (M : Matrix (State V ι) (State V ι) ℝ) (g₀ : Sym2 V → ι) :
    ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, absorptionProb M ∅ (univ.erase v, g₀)

/-- **A single recurrence class whose states are aperiodic.** For a real matrix `Q` indexed by a
finite type, some state `j` and some `m` have `(Qᵐ) i j > 0` for every state `i`: the chain with
transition matrix `Q` reaches `j` in exactly `m` steps from every state with positive
probability. This is the form in which the source's hypothesis on the game transitions, a single
recurrence class whose states are aperiodic, is stated here.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Appendix A. The source does not state this form; it
asks that the chain have only one recurrence class and that its states be aperiodic. -/
def HasSingleAperiodicRecurrenceClass (Q : Matrix ι ι ℝ) : Prop :=
  ∃ m : ℕ, ∃ j : ι, ∀ i, 0 < (Q ^ m) i j

/-- **A comparison of fixation probabilities under weak selection on large regular graphs.**
`WeakSelectionOnLargeRegularGraphs k b c P rule R` says that there is `N₀` such that for every
connected `k`-regular simple graph `G` on `N ≥ N₀` vertices, all initial games `g₀`, `g₀'` and all
sufficiently small `δ > 0`, the relation `R ρ_C ρ_D` holds between the fixation probability
`ρ_C` of a single cooperator with initial games `g₀` and the fixation probability `ρ_D` of a single
defector with initial games `g₀'`, in the model `transitionMatrix G b c P rule δ`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3.1 (weak selection, `N` much larger than `k`)
and Appendix A (no dependence on the initial games). The source does not state this form; it
states its rules under weak selection for `N ≫ k`, and the threshold `N₀`, the same for all graphs
and initial games, is this formalization's reading. -/
def WeakSelectionOnLargeRegularGraphs (k : ℕ) (b : ι → ℝ) (c : ℝ) (P : Fin 3 → Matrix ι ι ℝ)
    (rule : UpdateRule) (R : ℝ → ℝ → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.Connected →
    G.IsRegularOfDegree k → ∀ g₀ g₀' : Sym2 (Fin N) → ι, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      R (coopFixationProb (transitionMatrix G b c P rule δ) g₀)
        (defectFixationProb (transitionMatrix G b c P rule δ) g₀')

/-- **Critical benefit-to-cost ratio with game transitions** (Su, McAvoy, Wang and Nowak 2019,
Eqs. 4, 5, A.1 and A.2). Let the games form a finite type `ι` with a designated game `i₁` (the
source's game `1`), and let game `i` be the donation game with benefit `b i` and cost `c > 0`, with
`b i > c` for all `i` and `b i ≤ b i₁` (game `i₁` is the most valuable). For `s ∈ {0, 1, 2}` let
`P s` be a row-stochastic matrix on `ι`, the probabilities `p_ij(s)` that a game `i` played by a
pair with `s` cooperators is followed by the game `j`, such that the chain with matrix `P s` has a
single recurrence class whose states are aperiodic (`HasSingleAperiodicRecurrenceClass`), and let
`u s` be its stationary distribution: `u s ᵥ* P s = u s` and `∑_j u s j = 1`. Write
`Δb_i = b i₁ - b i`. In the model `transitionMatrix` on connected `k`-regular graphs, with
`ρ_C` and `ρ_D` the fixation probabilities of a single cooperator and a single defector placed at a
uniformly random vertex (`coopFixationProb`, `defectFixationProb`), whatever the initial games:

* under death–birth updating, with `ξ_i = (k - 1)/2 · u_i(1) - (k + 1)/2 · u_i(2)`: if
  `b i₁ / c > k - ∑_{i ≠ i₁} ξ_i Δb_i / c`, then `ρ_C > ρ_D`, and if
  `b i₁ / c < k - ∑_{i ≠ i₁} ξ_i Δb_i / c`, then `ρ_C < ρ_D`;
* under birth–death and pairwise-comparison updating, with `ξ_i = (u_i(1) - u_i(2)) / 2`: if
  `∑_{i ≠ i₁} ξ_i Δb_i / c > 1`, then `ρ_C > ρ_D`, and if `∑_{i ≠ i₁} ξ_i Δb_i / c < 1`, then
  `ρ_C < ρ_D`;

each comparison holding for all sufficiently small `δ > 0` on every connected `k`-regular graph
with at least `N₀` vertices, where `N₀` depends neither on the graph nor on the initial games
(`WeakSelectionOnLargeRegularGraphs`). The
source states the rules for `N ≫ k` under weak selection as "if and only if"; the two strict
implications are that reading. The hypotheses `b i > c` and `b i ≤ b i₁` are part of the source's
setting but play no role in the conclusion, so they carry a leading `_`; the hypotheses on `P 0`
and `u 0` are the source's too, although `ξ_i` involves only `u 1` and `u 2`.

Source: Q. Su, A. McAvoy, L. Wang and M. A. Nowak, "Evolutionary dynamics with game
transitions", arXiv:1905.10269v2, published in Proc. Natl. Acad. Sci. USA 116 (2019)
25398–25404: Section 3.3, Eqs. 4 and 5, Appendix A, Eqs. A.1 and
A.2, and SI Appendix, Section SI.3.2. The source derives the rules for large random regular graphs
by letting the games reach their stationary distributions between strategy changes and applying
the sigma rule to the resulting effective game; it does not prove them for every connected
`k`-regular graph with a threshold `N₀` as stated here. -/
public theorem_wanted critical_benefit_to_cost_ratio (k : ℕ) (b : ι → ℝ) (c : ℝ) (i₁ : ι)
    (P : Fin 3 → Matrix ι ι ℝ) (u : Fin 3 → ι → ℝ) (hc : 0 < c) (_hbc : ∀ i, c < b i)
    (_hb₁ : ∀ i, b i ≤ b i₁) (hP : ∀ s, P s ∈ Matrix.rowStochastic ℝ ι)
    (hrec : ∀ s, HasSingleAperiodicRecurrenceClass (P s)) (hu : ∀ s, u s ᵥ* P s = u s)
    (hu₁ : ∀ s, ∑ j, u s j = 1) :
    ((k - ∑ i ∈ univ.erase i₁,
          (((k : ℝ) - 1) / 2 * u 1 i - ((k : ℝ) + 1) / 2 * u 2 i) * (b i₁ - b i) / c < b i₁ / c →
        WeakSelectionOnLargeRegularGraphs k b c P .deathBirth (· > ·)) ∧
      (b i₁ / c < k - ∑ i ∈ univ.erase i₁,
          (((k : ℝ) - 1) / 2 * u 1 i - ((k : ℝ) + 1) / 2 * u 2 i) * (b i₁ - b i) / c →
        WeakSelectionOnLargeRegularGraphs k b c P .deathBirth (· < ·))) ∧
    ∀ rule, rule ≠ UpdateRule.deathBirth →
      (1 < ∑ i ∈ univ.erase i₁, (u 1 i - u 2 i) / 2 * (b i₁ - b i) / c →
          WeakSelectionOnLargeRegularGraphs k b c P rule (· > ·)) ∧
        (∑ i ∈ univ.erase i₁, (u 1 i - u 2 i) / 2 * (b i₁ - b i) / c < 1 →
          WeakSelectionOnLargeRegularGraphs k b c P rule (· < ·))

end WantedExt.Biology.Ecology.GameTransitionsWanted
