/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Error bounds for the N-intertwined mean field approximation

Markov processes on a finite vertex set `V` with a finite state set `S` in which at most one
vertex changes its state at a time, and the error of the N-intertwined mean field approximation
(NIMFA), the closed system obtained by replacing every joint probability by the product of the
marginals.

An order `m` interaction lets the `m`-tuple `js = (j₁, …, jₘ)`, in states `ss`, move vertex `i`
from state `s₀` to state `s₁` at rate `r m js i ss s₀ s₁`, with `0 ≤ m ≤ M`; `IsRateSystem`
collects the conventions the rates obey. `IsLaw` is the Kolmogorov forward equation for the law
of the configuration, started from a product law, `marginal` reads the occupation probabilities
`y_{i,s}(t)` off it, and `IsNIMFA` is the NIMFA system `z_{i,s}(t)` started from the same
marginals.

The wanted statements are the uniform (`ℓ^∞`) error bound and its matching lower bound on
unweighted graphs, the average (`ℓ¹`) error bounds for symmetric pair interactions with their two
matching lower bounds, and the concentration bound for the fraction of a subpopulation in a
state. The source's asymptotic consequences of these inequalities, such as its Corollary 4.21 and
the resulting `Θ(1 / d̄)` order of the average error, are not restated separately.

## References

The model, the definitions and the results below are those of Dániel Keliger and Balázs Ráth,
"Concentration and mean field approximation results for Markov processes on large networks",
Stochastic Processes and their Applications 200 (2026), 105003,
https://doi.org/10.1016/j.spa.2026.105003. Section and result numbers cited in this file are
those of arXiv:2408.16908v2.
-/

@[expose] public section

namespace WantedExt.Biology.NIMFAErrorBoundsWanted

open Finset

open scoped Matrix.Norms.L2Operator

section Model

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Interaction rates on a vertex set `V` with state set `S`: `r m js i ss s₀ s₁` is the rate at
which the `m`-tuple of vertices `js`, being in the states `ss`, moves vertex `i` from state `s₀`
to state `s₁`. Only one vertex changes its state at a time, and `m = 0` describes a vertex
changing its own state.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1. -/
abbrev Rates (V S : Type*) := (m : ℕ) → (Fin m → V) → V → (Fin m → S) → S → S → ℝ

/-- The conventions the interaction rates `r` obey at every order `m ≤ M`: rates between distinct
states are nonnegative, the rate of a vertex staying in a state records the total rate of leaving
it with a minus sign, rates vanish when two of the `m + 1` vertices involved coincide, and
permuting the interacting tuple together with its states leaves a rate unchanged. Orders above
`M` are left free, and no definition below reads them.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1, including
equations (1) and (2). -/
structure IsRateSystem (M : ℕ) (r : Rates V S) : Prop where
  /-- A rate between two distinct states is nonnegative. -/
  nonneg : ∀ m ≤ M, ∀ (js : Fin m → V) (i : V) (ss : Fin m → S) (s₀ s₁ : S),
    s₀ ≠ s₁ → 0 ≤ r m js i ss s₀ s₁
  /-- The rate of staying in a state is minus the total rate of leaving it. -/
  diag : ∀ m ≤ M, ∀ (js : Fin m → V) (i : V) (ss : Fin m → S) (s : S),
    r m js i ss s s = -∑ s₁ ∈ univ.erase s, r m js i ss s s₁
  /-- A rate vanishes when two of the vertices `j₁, …, jₘ, i` coincide. -/
  vanish : ∀ m ≤ M, ∀ (js : Fin m → V) (i : V) (ss : Fin m → S) (s₀ s₁ : S),
    (¬ Function.Injective js ∨ ∃ l, js l = i) → r m js i ss s₀ s₁ = 0
  /-- Permuting the interacting tuple and its states leaves a rate unchanged. -/
  perm : ∀ m ≤ M, ∀ (σ : Equiv.Perm (Fin m)) (js : Fin m → V) (i : V) (ss : Fin m → S)
    (s₀ s₁ : S), r m (js ∘ σ) i (ss ∘ σ) s₀ s₁ = r m js i ss s₀ s₁

/-- The total rate `r̄⁽ᵐ⁾_{js i}` at which the `m`-tuple `js` can influence vertex `i` through an
order `m` interaction, summed over the states of `js` and over all ordered pairs of distinct
states of `i`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1,
equation (3). -/
noncomputable def totalRate (r : Rates V S) (m : ℕ) (js : Fin m → V) (i : V) : ℝ :=
  ∑ ss : Fin m → S, ∑ s₀ : S, ∑ s₁ ∈ univ.erase s₀, r m js i ss s₀ s₁

/-- The incoming rate `δ⁽ᵐ⁾_i` of vertex `i` through order `m` interactions, the total rate
`totalRate` summed over the `m`-tuples and corrected for the overcounting of their permutations.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1,
equation (4). -/
noncomputable def incomingRate (r : Rates V S) (m : ℕ) (i : V) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∑ js : Fin m → V, totalRate r m js i

/-- `d` is the maximal incoming rate `δ_max`: the greatest incoming rate `incomingRate r m i`
over the vertices `i` and the interaction orders `1 ≤ m ≤ M`, self-interactions excluded. No `d`
has the property when `M = 0`, where there is no such order, exactly as the source leaves
`δ_max` undefined there.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1,
equation (5). -/
def IsMaxIncomingRate (M : ℕ) (r : Rates V S) (d : ℝ) : Prop :=
  IsGreatest {x : ℝ | ∃ m, 1 ≤ m ∧ m ≤ M ∧ ∃ i : V, x = incomingRate r m i} d

/-- The influence `r̃_{j i}` of vertex `j` on vertex `i`: the total rate of the interactions `j`
takes part in that could change the state of `i`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1,
equation (6). -/
noncomputable def influence (M : ℕ) (r : Rates V S) (j i : V) : ℝ :=
  ∑ m ∈ Icc 1 M, (m.factorial : ℝ)⁻¹ *
    ∑ ks ∈ univ.filter (fun ks : Fin m → V => ∃ l, ks l = j), totalRate r m ks i

/-- `x` is the maximal influence `r̃_max`: the greatest influence `influence M r j i` over all
pairs of vertices. The influence of a vertex on itself vanishes, since a rate vanishes when two
of the vertices involved coincide.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1,
equation (7). -/
def IsMaxInfluence (M : ℕ) (r : Rates V S) (x : ℝ) : Prop :=
  IsGreatest (Set.range fun q : V × V => influence M r q.1 q.2) x

/-- The rate at which vertex `i` moves to state `s` when the configuration is `σ`, the sum over
the interaction orders `0 ≤ m ≤ M` of the rates of all `m`-tuples in their current states. By the
conventions of `IsRateSystem` this is minus the total rate of leaving `σ i` when `s = σ i`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.3, the
infinitesimal generator `𝒜`. -/
noncomputable def jumpRate (M : ℕ) (r : Rates V S) (σ : V → S) (i : V) (s : S) : ℝ :=
  ∑ m ∈ range (M + 1),
    (m.factorial : ℝ)⁻¹ * ∑ js : Fin m → V, r m js i (fun l => σ (js l)) (σ i) s

/-- `y₀` assigns each vertex a probability distribution on the states.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1, where the
initial states of the vertices are independent, and Section 3.3, where each `y_i(t)` is a
probability vector. -/
def IsInitialDistribution (y₀ : V → S → ℝ) : Prop :=
  (∀ i s, 0 ≤ y₀ i s) ∧ ∀ i, ∑ s, y₀ i s = 1

/-- `p t` is the law of the configuration at time `t ≥ 0`: the vertices start independently with
distributions `y₀`, and `p` solves the Kolmogorov forward equation of the interaction rates `r`
of order at most `M`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.1, the Markov
process with independent initial states, and Section 3.3, its Kolmogorov forward equation. -/
def IsLaw (M : ℕ) (r : Rates V S) (y₀ : V → S → ℝ) (p : ℝ → (V → S) → ℝ) : Prop :=
  (∀ σ : V → S, p 0 σ = ∏ i, y₀ i (σ i)) ∧
    ∀ (σ : V → S) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun u => p u σ)
        (∑ i : V, ∑ s : S,
          jumpRate M r (Function.update σ i s) i (σ i) * p t (Function.update σ i s))
        (Set.Ici 0) t

/-- The occupation probability `y_{i,s}(t)` that vertex `i` is in state `s` at time `t`, read off
the law `p`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.3,
equation (14). -/
noncomputable def marginal (p : ℝ → (V → S) → ℝ) (t : ℝ) (i : V) (s : S) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : V → S => σ i = s), p t σ

/-- `z` solves the NIMFA system for the interaction rates `r` of order at most `M`: the marginal
equations with every joint probability replaced by the product of the marginals, started from the
initial distributions `y₀`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.3,
equation (17). -/
def IsNIMFA (M : ℕ) (r : Rates V S) (y₀ : V → S → ℝ) (z : ℝ → V → S → ℝ) : Prop :=
  (∀ i s, z 0 i s = y₀ i s) ∧
    ∀ (i : V) (s : S) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun u => z u i s)
        (∑ m ∈ range (M + 1), (m.factorial : ℝ)⁻¹ *
          ∑ js : Fin m → V, ∑ ss : Fin m → S, ∑ s₀ : S,
            r m js i ss s₀ s * z t i s₀ * ∏ l, z t (js l) (ss l))
        (Set.Ici 0) t

/-- The average error of NIMFA at time `t`, the mean over the vertices of the largest error over
the states.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, the left-hand side of
Theorem 4.16. -/
noncomputable def averageError [Nonempty S] (p : ℝ → (V → S) → ℝ) (z : ℝ → V → S → ℝ)
    (t : ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ *
    ∑ i : V, (univ : Finset S).sup' univ_nonempty fun s => |marginal p t i s - z t i s|

/-- The fraction of the vertices of `𝓜` that are in state `s` in the configuration `σ`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Theorem 4.4,
equation (22). -/
noncomputable def stateFraction (𝓜 : Finset V) (s : S) (σ : V → S) : ℝ :=
  (𝓜.card : ℝ)⁻¹ * ∑ i ∈ 𝓜, if σ i = s then 1 else 0

/-- The variance of `f` under the law `p t`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, the variance bounded in
Theorem 4.4. -/
noncomputable def varianceAt (p : ℝ → (V → S) → ℝ) (t : ℝ) (f : (V → S) → ℝ) : ℝ :=
  ∑ σ : V → S, p t σ * f σ ^ 2 - (∑ σ : V → S, p t σ * f σ) ^ 2

/-- The SI process on the weighted graph `w`, as interaction rates with `S = Bool` (`false`
susceptible, `true` infected): an infected vertex `j` infects a susceptible vertex `i` at rate
`w j i` through an order `1` interaction, and there is no recovery. For `w` nonnegative with a
zero diagonal these rates satisfy `IsRateSystem 1`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; arXiv:2408.16908v2, Section 3.4, the
simplicial SIS process with `M = 1` and zero recovery rates, which that section calls the
simplicial SI process. -/
noncomputable def siRates (w : V → V → ℝ) :
    (m : ℕ) → (Fin m → V) → V → (Fin m → Bool) → Bool → Bool → ℝ
  | 1, js, i, ss, s₀, s₁ =>
    if ss 0 = true ∧ s₀ = false then (if s₁ = true then w (js 0) i else -w (js 0) i) else 0
  | _, _, _, _, _, _ => 0

end Model

/-- **Uniform error bound for NIMFA.** For interaction rates of order at most `M` with maximal
incoming rate `δ_max` and maximal influence `r̃_max`, the occupation probabilities `y_{i,s}(t)`
and their NIMFA approximation `z_{i,s}(t)` satisfy, at every time `t ≥ 0`, every vertex `i` and
every state `s`,
`|y_{i,s}(t) - z_{i,s}(t)| ≤ 2 M t exp (2 M δ_max t) r̃_max`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3
and Theorem 4.14. -/
theorem_wanted abs_marginal_sub_nimfa_le
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (M : ℕ) (r : Rates V S) (hr : IsRateSystem M r)
    (y₀ : V → S → ℝ) (hy₀ : IsInitialDistribution y₀)
    (p : ℝ → (V → S) → ℝ) (hp : IsLaw M r y₀ p)
    (z : ℝ → V → S → ℝ) (hz : IsNIMFA M r y₀ z)
    (dmax rmax : ℝ) (hdmax : IsMaxIncomingRate M r dmax) (hrmax : IsMaxInfluence M r rmax)
    (t : ℝ) (ht : 0 ≤ t) (i : V) (s : S) :
    |marginal p t i s - z t i s| ≤
      2 * (M : ℝ) * t * Real.exp (2 * (M : ℝ) * dmax * t) * rmax

/-- **The uniform error bound is sharp in the maximal influence.** Take the SI process on a
finite simple graph `G` whose average degree `d̄` is at least `1`, with the infection rates
`r̄_{j i} = a_{j i} / d̄` of its adjacency matrix, so that the maximal influence is `1 / d̄`. Start
a vertex `i₀` whose degree is at least `d̄` infected with probability `1 / 2` and every other
vertex susceptible. Then at time `1`
`|y_{i₀,I}(1) - z_{i₀,I}(1)| ≥ 1 / (32 d̄)`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3
and Theorem 4.15 (II). -/
theorem_wanted le_abs_marginal_sub_nimfa_of_simpleGraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dbar : ℝ) (hdbar : dbar = (∑ i, (G.degree i : ℝ)) / Fintype.card V) (hdbar1 : 1 ≤ dbar)
    (i₀ : V) (hi₀ : dbar ≤ G.degree i₀)
    (y₀ : V → Bool → ℝ)
    (hy₀ : y₀ = fun i b => if i = i₀ then 1 / 2 else if b = true then 0 else 1)
    (p : ℝ → (V → Bool) → ℝ)
    (hp : IsLaw 1 (siRates fun j i => G.adjMatrix ℝ j i / dbar) y₀ p)
    (z : ℝ → V → Bool → ℝ)
    (hz : IsNIMFA 1 (siRates fun j i => G.adjMatrix ℝ j i / dbar) y₀ z) :
    1 / (32 * dbar) ≤ |marginal p 1 i₀ true - z 1 i₀ true|

/-- **Average error bounds for NIMFA with symmetric pair interactions.** For pair interactions
(`M = 1`) whose matrix of total rates `R = (r̄_{j i})` is symmetric, with maximal incoming rate
`δ_max`, the average error at a time `t ≥ 0` satisfies both
`(1/N) ∑ᵢ maxₛ |y_{i,s}(t) - z_{i,s}(t)| ≤ 4 t² exp (3 δ_max t) (1/N) ∑ₘ (R²)ₘₘ` and
`(1/N) ∑ᵢ maxₛ |y_{i,s}(t) - z_{i,s}(t)| ≤ 4 t² exp (3 ‖R‖₂ t) √((1/N) ∑ₘ ((R²)ₘₘ)²)`,
where `‖R‖₂` is the operator norm of `R` on Euclidean space, and the quantity controlling the
first bound is the squared Frobenius norm of `R`: `(1/N) ∑ₘ (R²)ₘₘ = (1/N) ∑_{i,j} (R i j)²`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3,
Theorem 4.16 and Remark 4.17. -/
theorem_wanted averageError_le
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (r : Rates V S) (hr : IsRateSystem 1 r)
    (y₀ : V → S → ℝ) (hy₀ : IsInitialDistribution y₀)
    (p : ℝ → (V → S) → ℝ) (hp : IsLaw 1 r y₀ p)
    (z : ℝ → V → S → ℝ) (hz : IsNIMFA 1 r y₀ z)
    (R : Matrix V V ℝ) (hR : R = fun j i => totalRate r 1 (fun _ => j) i)
    (hsymm : R.transpose = R)
    (dmax : ℝ) (hdmax : IsMaxIncomingRate 1 r dmax)
    (t : ℝ) (ht : 0 ≤ t) :
    averageError p z t ≤
        4 * t ^ 2 * Real.exp (3 * dmax * t) * ((Fintype.card V : ℝ)⁻¹ * ∑ m, (R * R) m m) ∧
      averageError p z t ≤ 4 * t ^ 2 * Real.exp (3 * ‖R‖ * t) *
        Real.sqrt ((Fintype.card V : ℝ)⁻¹ * ∑ m, (R * R) m m ^ 2) ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ m, (R * R) m m =
        (Fintype.card V : ℝ)⁻¹ * ∑ i, ∑ j, R i j ^ 2

/-- **Lower bound on the average error of NIMFA.** For the SI process on a weighted graph `w`
with nonnegative weights and a zero diagonal, not necessarily symmetric, started with every
vertex infected independently with probability `1 / 2`, the average error at time `1` satisfies
`(1/N) ∑ᵢ |y_{i,I}(1) - z_{i,I}(1)| ≥ (1/16) (1/N) ∑_{i,j} exp (-(δ_i + δ_j)) (w j i)²`,
where `δ_i` is the incoming rate of vertex `i`.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3
and Theorem 4.20. -/
theorem_wanted le_average_abs_marginal_sub_nimfa
    {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ i, w i i = 0) (hwnonneg : ∀ j i, 0 ≤ w j i)
    (y₀ : V → Bool → ℝ) (hy₀ : y₀ = fun _ _ => 1 / 2)
    (p : ℝ → (V → Bool) → ℝ) (hp : IsLaw 1 (siRates w) y₀ p)
    (z : ℝ → V → Bool → ℝ) (hz : IsNIMFA 1 (siRates w) y₀ z) :
    (16 : ℝ)⁻¹ * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
        Real.exp (-(incomingRate (siRates w) 1 i + incomingRate (siRates w) 1 j)) * w j i ^ 2) ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, |marginal p 1 i true - z 1 i true|

/-- **Lower bound on the average error of NIMFA on a simple graph.** For the SI process on a
finite simple graph `G` with the infection rates `r̄_{j i} = a_{j i} / d̄` of its adjacency matrix
and average degree `d̄`, started with every vertex infected independently with probability `1 / 2`,
the average error at time `1` satisfies
`(1/N) ∑ᵢ |y_{i,I}(1) - z_{i,I}(1)| ≥ (1/32) exp (-8 ‖R‖₂²) / d̄`,
where `‖R‖₂` is the operator norm of the rate matrix `R` on Euclidean space.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3
and Theorem 4.22. -/
theorem_wanted le_average_abs_marginal_sub_nimfa_of_simpleGraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dbar : ℝ) (hdbar : dbar = (∑ i, (G.degree i : ℝ)) / Fintype.card V)
    (R : Matrix V V ℝ) (hR : R = fun j i => G.adjMatrix ℝ j i / dbar)
    (y₀ : V → Bool → ℝ) (hy₀ : y₀ = fun _ _ => 1 / 2)
    (p : ℝ → (V → Bool) → ℝ)
    (hp : IsLaw 1 (siRates fun j i => G.adjMatrix ℝ j i / dbar) y₀ p)
    (z : ℝ → V → Bool → ℝ)
    (hz : IsNIMFA 1 (siRates fun j i => G.adjMatrix ℝ j i / dbar) y₀ z) :
    (32 : ℝ)⁻¹ * Real.exp (-(8 * ‖R‖ ^ 2)) / dbar ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, |marginal p 1 i true - z 1 i true|

/-- **Concentration of the fraction of a subpopulation in a state.** For pair interactions
(`M = 1`) with matrix of total rates `R = (r̄_{j i})` and a nonempty set of vertices `𝓜`, the
fraction of `𝓜` in a state `s` at a time `t ≥ 0` satisfies
`Var (ξ̄^𝓜_s(t)) ≤ exp (2 ‖R‖₂ t) / |𝓜|`,
where `‖R‖₂` is the operator norm of `R` on Euclidean space.

Source: Dániel Keliger and Balázs Ráth, "Concentration and mean field approximation results for
Markov processes on large networks", Stochastic Processes and their Applications 200 (2026),
105003, https://doi.org/10.1016/j.spa.2026.105003; numbering as in arXiv:2408.16908v2, Section 3
and Theorem 4.4. -/
theorem_wanted varianceAt_stateFraction_le
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (r : Rates V S) (hr : IsRateSystem 1 r)
    (y₀ : V → S → ℝ) (hy₀ : IsInitialDistribution y₀)
    (p : ℝ → (V → S) → ℝ) (hp : IsLaw 1 r y₀ p)
    (R : Matrix V V ℝ) (hR : R = fun j i => totalRate r 1 (fun _ => j) i)
    (𝓜 : Finset V) (h𝓜 : 𝓜.Nonempty) (s : S) (t : ℝ) (ht : 0 ≤ t) :
    varianceAt p t (stateFraction 𝓜 s) ≤ (𝓜.card : ℝ)⁻¹ * Real.exp (2 * ‖R‖ * t)

end WantedExt.Biology.NIMFAErrorBoundsWanted
