# False-negative control with a minimum coverage

Let `G` be a finite sketch of a countable
type of `k`-mers, let `C` be the minimum coverage, and let `H` be any finite set of `k`-mers with
`C |G| ≤ |H|` (for instance the `k`-mers of the reference that the sample covers). Let `A ≥ 0` be
the ANI threshold, `α ≤ 1` the level, and let the true ANI `a ∈ [0, 1]` satisfy `A ≤ a`. Then the
randomly mutated sketch `H^a` contains fewer than `q(⌊C |G|⌋, k, A, α)` `k`-mers with probability
at most `1 - α`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.4, Algorithm 2, https://doi.org/10.1093/bioinformatics/btae047.
