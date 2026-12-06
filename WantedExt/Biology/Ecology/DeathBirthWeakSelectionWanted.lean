/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weak-selection fixation under death-Birth updating: the coalescence-time formula

On a connected weighted undirected graph `G` on `N ≥ 2` vertices with no self-loops, under
death-Birth updating, a single mutant of fitness `r = 1 + δ` placed at a uniformly random
vertex fixates with probability
`ρ_G(1 + δ) = 1 / N + δ (N_eff - 2) / (2N) + O(δ²)`, where the effective population size
`N_eff = ∑_i π_i τ_i` weights the remeeting times `τ_i` by the random-walk stationary
distribution `π`. Hence `G` amplifies weak selection relative to the complete graph when
`N_eff > N`, and suppresses it when `N_eff < N`.

The fixation probability `ρ_G` is `DeathBirthMoran.fixationProb`; the complete-graph baseline
is the page's closed form in terms of `moranFixation`.

Sources: B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, "Transient amplifiers of selection and reducers of
fixation for death-Birth updating on graphs", PLoS Comput. Biol. 16 (2020) e1007529,
Eqs. (1), (4)–(10) and S1 Appendix, https://doi.org/10.1371/journal.pcbi.1007529.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DeathBirthMoran
public import Domains.Biology.Ecology.IsothermalTheorem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Basic

@[expose] public section

namespace WantedExt.Biology.Ecology.DeathBirthWeakSelectionWanted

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

/-- **Coalescence-time formula for weak-selection fixation under death-Birth updating**
(Allen et al. 2020, Eqs. (4)–(10)). Let `G` be a connected weighted undirected graph on
`N ≥ 2` vertices with symmetric nonnegative weights and no self-loops, and let `τ` solve the
coalescence-time equations. Then with `r = 1 + δ`, the death-Birth fixation probability of a
uniformly placed single mutant satisfies
`ρ_G(1 + δ) = 1 / N + δ (N_eff - 2) / (2N) + O(δ²)`. Hence, if `N_eff > N` then `G` beats the
complete graph on both sides of neutrality (`ρ_G < ρ_{K_N}` for `r < 1` and
`ρ_G > ρ_{K_N}` for `r > 1` on some interval `(a, 1) ∪ (1, b)`), and if `N_eff < N` the reverse
holds: `G` amplifies weak selection in the first case and suppresses it in the second.

Source: Allen et al. (2020), Eqs. (4)–(10) and S1 Appendix. -/
public theorem_wanted fixationProb_weakSelection {N : ℕ} (hN : 2 ≤ N)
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
        (∀ r, 1 < r → r < b → fixationProb W r < completeFixation N r))

end WantedExt.Biology.Ecology.DeathBirthWeakSelectionWanted
