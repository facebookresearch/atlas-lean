# Hawk–dove payoff

The expected payoff of a cell that is aggressive with probability `a`
against an opponent aggressive with probability `b`, contesting a resource of value `v` with
fighting cost `c`: `u(a, b) = (v / 2) (1 - b) + (c / 2) (v / c - b) a`. Two aggressive cells
fight and each wins `v` with probability `1 / 2` at cost `c` to the loser, an aggressive cell
takes the resource from a passive one, and of two passive cells one withdraws, each with
probability `1 / 2`, and the other takes the resource. The formula is defined for all real
arguments; it is this expectation for `a, b ∈ [0, 1]` and `c > 0`.

## Sources

- Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587, Eq. (1).
