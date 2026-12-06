# Survival probability and shape theorem of the biased voter model on stacked lattices

Let `w ≥ 1` and `β > 0`. Then:

1. **Survival.** For every probability space `(Ω, P)` with `Ω : Type`, every filtration `ℱ` and
   every biased voter process `ξ` on `ℤ² × ℤ_w` with selective advantage `β` started from the
   single type-1 site `0` (`IsBiasedVoterProcess w β P ℱ ξ {0}`), the event that `ξ t ω ≠ ∅` for
   every `t ≥ 0` has probability `β / (1 + β)`.
2. **Asymptotic shape.** There are a set `X ⊆ ℝ²` and a real `c` such that `X` is an asymptotic
   shape for `w` and `β` (`IsAsymptoticShape w β X`) and `{a : ∃ b, (a, b) ∈ X} = [-c, c]`.

## Sources

- J. Foo, E. B. Gunnarsson, K. Leder and K. Storey, "Spread of premalignant mutant clones and cancer initiation in multilayered tissue", arXiv:2007.03366v2, Section 2, Eqs. (1), (4) and (5), and Section 6.11.
