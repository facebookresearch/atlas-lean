/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

/-!
# Stable coexistence of cooperators and defectors in the snowdrift game

Two strategies, cooperate (`0`) and defect (`1`), with benefit `b` and cost `c`, `b > c > 0`.
A cooperator pays the cost of a benefit both players receive; two cooperators share the cost.
The replicator equation for the snowdrift payoff matrix reduces to a cubic scalar equation
whose interior rest point attracts every interior orbit, while both pure states are invaded
by the rare strategy.
-/

@[expose] public section

namespace WantedExt.Biology.SnowdriftCoexistenceWanted

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.Replicator (IsSolution IsRestPoint meanFitness)

/-- **Snowdrift game payoff matrix.** For benefit `b` and cost `c`, the entry in row `i` and
column `j` is the payoff to strategy `i` against `j`, where `0` is cooperate and `1` is
defect: `b - c / 2` for `C` against `C`, `b - c` for `C` against `D`, `b` for `D` against `C`
and `0` for `D` against `D`.

Source: B. Allen and M. A. Nowak, "Cooperation and the fate of microbial societies",
PLoS Biology 11 (2013), e1001549, https://doi.org/10.1371/journal.pbio.1001549. -/
noncomputable def payoffMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b - c / 2, b - c; b, 0]

/-- **Stable coexistence of cooperators and defectors in the snowdrift game.** Let `b > c > 0`,
let `A` be the snowdrift payoff matrix (`payoffMatrix b c`) and `xs = 2 * (b - c) / (2 * b - c)`.
Consider the replicator equation (`IsSolution`, solutions for `t ≥ 0`) for the fitness
`z ↦ A *ᵥ z` on states `z = (z₀, z₁)`, where `z₀` is the cooperator frequency, with rest points
`IsRestPoint`. The simplex is stated explicitly as `(∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1`.

1. `xs = (b - c) / (b - c / 2)` and `0 < xs < 1`.
2. For every `x`, at `(x, 1 - x)` the fitnesses are `f_C(x) = x * (b - c / 2) + (1 - x) * (b - c)`
   and `f_D(x) = x * b`, the mean fitness is `x * f_C(x) + (1 - x) * f_D(x)`, `f_C(x)` exceeds
   the mean by `(1 - x) * (f_C(x) - f_D(x))`, and `f_C(x) - f_D(x) = (b - c) - x * (b - c / 2)`.
3. Every solution `y` with `∑ i, y 0 i = 1` has, for every `t ≥ 0`, `y₁(t) = 1 - y₀(t)` and
   `y₀'(t) = y₀(t) * (1 - y₀(t)) * ((b - c) - y₀(t) * (b - c / 2))`.
4. A state of the simplex is a rest point iff its cooperator frequency is `0`, `1` or `xs`;
   and `x * (1 - x) * ((b - c) - x * (b - c / 2)) = 0` iff `x` is `0`, `1` or `xs`.
5. For every `x`: `f_C(x) > f_D(x)` if `x < xs`, `f_C(x) < f_D(x)` if `xs < x`, and
   `f_C(x) = f_D(x)` iff `x = xs`.
6. Every solution starting in the simplex with `0 < y₀(0) < 1` converges to the interior rest
   point: `y(t) → (xs, 1 - xs)` and `y₀(t) → xs` as `t → ∞`. This global interior attraction
   is the formal reading of "cooperators and defectors coexist stably".
7. At the all-defector state `(0, 1)` a rare cooperator earns more than a defector, and at the
   all-cooperator state `(1, 0)` a rare defector earns more than a cooperator. These invasion
   advantages are the formal reading of "both pure states are unstable".

Sources: B. Allen and M. A. Nowak, "Cooperation and the fate of microbial societies",
PLoS Biology 11 (2013), e1001549, https://doi.org/10.1371/journal.pbio.1001549 (snowdrift
coexistence; the invertase system; eco-evolutionary feedback); J. Gore, H. Youk and
A. van Oudenaarden, "Snowdrift game dynamics and facultative cheating in yeast",
Nature 459 (2009), 253-256 (the invertase snowdrift experiment; background); A. Sanchez and
J. Gore, "Feedback between population and evolutionary dynamics determines the fate of social
microbial populations", PLoS Biology 11 (2013), e1001547,
https://doi.org/10.1371/journal.pbio.1001547; J. Hofbauer and K. Sigmund,
"Evolutionary game dynamics", Bulletin of the American Mathematical Society 40 (2003),
479-519 (replicator dynamics of two-strategy games; background). -/
public theorem_wanted snowdrift_stable_coexistence {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    let A := payoffMatrix b c
    let xs := 2 * (b - c) / (2 * b - c)
    (b - c) / (b - c / 2) = xs ∧ 0 < xs ∧ xs < 1 ∧
    (∀ x : ℝ, (A *ᵥ ![x, 1 - x]) 0 = x * (b - c / 2) + (1 - x) * (b - c) ∧
      (A *ᵥ ![x, 1 - x]) 1 = x * b ∧
      meanFitness (fun z => A *ᵥ z) ![x, 1 - x] =
        x * (A *ᵥ ![x, 1 - x]) 0 + (1 - x) * (A *ᵥ ![x, 1 - x]) 1 ∧
      (A *ᵥ ![x, 1 - x]) 0 - meanFitness (fun z => A *ᵥ z) ![x, 1 - x] =
        (1 - x) * ((A *ᵥ ![x, 1 - x]) 0 - (A *ᵥ ![x, 1 - x]) 1) ∧
      (A *ᵥ ![x, 1 - x]) 0 - (A *ᵥ ![x, 1 - x]) 1 = (b - c) - x * (b - c / 2)) ∧
    (∀ y : ℝ → Fin 2 → ℝ, IsSolution (fun z => A *ᵥ z) y → ∑ i, y 0 i = 1 → ∀ t, 0 ≤ t →
      y t 1 = 1 - y t 0 ∧
        HasDerivAt (fun s => y s 0) (y t 0 * (1 - y t 0) * ((b - c) - y t 0 * (b - c / 2))) t) ∧
    (∀ z : Fin 2 → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 →
      (IsRestPoint (fun z => A *ᵥ z) z ↔ z 0 = 0 ∨ z 0 = 1 ∨ z 0 = xs)) ∧
    (∀ x : ℝ, x * (1 - x) * ((b - c) - x * (b - c / 2)) = 0 ↔ x = 0 ∨ x = 1 ∨ x = xs) ∧
    (∀ x : ℝ, (x < xs → (A *ᵥ ![x, 1 - x]) 1 < (A *ᵥ ![x, 1 - x]) 0) ∧
      (xs < x → (A *ᵥ ![x, 1 - x]) 0 < (A *ᵥ ![x, 1 - x]) 1) ∧
      ((A *ᵥ ![x, 1 - x]) 0 = (A *ᵥ ![x, 1 - x]) 1 ↔ x = xs)) ∧
    (∀ y : ℝ → Fin 2 → ℝ, IsSolution (fun z => A *ᵥ z) y →
      (∀ i, 0 ≤ y 0 i) ∧ ∑ i, y 0 i = 1 → 0 < y 0 0 → y 0 0 < 1 →
      Tendsto y atTop (𝓝 ![xs, 1 - xs]) ∧ Tendsto (fun t => y t 0) atTop (𝓝 xs)) ∧
    (A *ᵥ ![0, 1]) 1 < (A *ᵥ ![0, 1]) 0 ∧ (A *ᵥ ![1, 0]) 0 < (A *ᵥ ![1, 0]) 1

end WantedExt.Biology.SnowdriftCoexistenceWanted
