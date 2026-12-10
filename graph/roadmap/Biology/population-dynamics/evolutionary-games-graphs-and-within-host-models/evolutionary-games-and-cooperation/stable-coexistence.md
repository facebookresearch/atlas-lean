# Stable coexistence of cooperators and defectors in the snowdrift game

Let `b > c > 0`, let
`A` be the snowdrift payoff matrix (`payoffMatrix b c`: payoffs `b - c / 2`, `b - c`, `b`, `0`,
strategy `0` cooperate and `1` defect) and let `x* = 2 (b - c) / (2 b - c)`. Consider the
replicator equation (`Replicator.IsSolution`, solutions for `t ≥ 0`) for the fitness `z ↦ A z` on
states `z = (z₀, z₁)`, where `z₀` is the cooperator frequency, with rest points
`Replicator.IsRestPoint`.

1. For every `x`, at the state `(x, 1 - x)` the fitnesses are
   `f_C(x) = x (b - c / 2) + (1 - x)(b - c)` and `f_D(x) = x b`, the mean fitness is
   `x f_C(x) + (1 - x) f_D(x)`, `f_C(x)` exceeds the mean fitness by
   `(1 - x)(f_C(x) - f_D(x))`, and `f_C(x) - f_D(x) = (b - c) - x (b - c / 2)`.
2. Every solution `y` with `y₀(0) + y₁(0) = 1` has, for every `t ≥ 0`, `y₁(t) = 1 - y₀(t)` and
   `y₀'(t) = y₀(t) (1 - y₀(t)) ((b - c) - y₀(t) (b - c / 2))`. Conversely, every `u` with
   `u'(t) = u(t) (1 - u(t)) ((b - c) - u(t) (b - c / 2))` for `t ≥ 0` gives the solution
   `t ↦ (u(t), 1 - u(t))`.
3. `x* = (b - c) / (b - c / 2)`, and `0 < x* < 1`.
4. A state `z` of the simplex is a rest point if and only if `z₀` is `0`, `1` or `x*`; and for
   every `x`, `x (1 - x) ((b - c) - x (b - c / 2)) = 0` if and only if `x` is `0`, `1` or `x*`.
5. For every `x`: `f_C(x) > f_D(x)` if `x < x*`, `f_C(x) < f_D(x)` if `x > x*`, and
   `f_C(x) = f_D(x)` if and only if `x = x*`.
6. From every state of the simplex starts a solution.
7. Every solution `y` starting in the simplex with `0 < y₀(0) < 1` has `0 < y₀(t) < 1` for all
   `t ≥ 0`, with `y₀'(t) > 0` when `y₀(t) < x*` and `y₀'(t) < 0` when `y₀(t) > x*`; if
   `y₀(0) ≤ x*`, then `y₀` is nondecreasing for `t ≥ 0` and stays at most `x*`; if
   `y₀(0) ≥ x*`, then `y₀` is nonincreasing for `t ≥ 0` and stays at least `x*`; and
   `y(t) → (x*, 1 - x*)`, so `y₀(t) → x*`, as `t → ∞`.
8. The interior rest point `(x*, 1 - x*)` is Lyapunov stable (`IsLyapunovStable`, distances in
   the sup norm). Neither pure state is: at the all-defector state `(0, 1)` a rare cooperator
   earns more than a defector (`f_C(0) = b - c > 0 = f_D(0)`), and at the all-cooperator state
   `(1, 0)` a rare defector earns more than a cooperator (`f_D(1) = b > b - c / 2 = f_C(1)`).
9. For the Prisoner's Dilemma matrix `P` (`prisonersDilemmaMatrix b c`: payoffs `b - c`, `-c`,
   `b`, `0`) and the fitness `z ↦ P z`: `f_C(x) - f_D(x) = -c` at every state `(x, 1 - x)`, from
   every state of the simplex starts a solution, and every solution starting in the simplex with
   defectors present (`y₁(0) > 0`) has `y₀(t) → 0` as `t → ∞`.

## Sources

- B. Allen and M. A. Nowak, PLoS Biology 11 (2013), e1001549 (coexistence in snowdrift games, extinction of cooperation in the Prisoner's Dilemma); F. Fu, M. A. Nowak and C. Hauert, J. Theor. Biol. 266 (2010), 358–366, Introduction (the two payoff matrices, and under the replicator dynamics the extinction of cooperation in the Prisoner's Dilemma and the stable coexistence of cooperators and defectors at the cooperator frequency `1 - c / (2 b - c) = x*` in the snowdrift game). The other clauses are direct computations, except the existence of solutions and the instability of the pure states, which follow from `Replicator.exists_isSolution_mulVec` and `EvolutionaryFolkTheoremWanted.isNash_of_isLyapunovStable`.
