# Martin's analytic determinacy theorem

Let $\kappa$ be a measurable cardinal, in any type universe. For every analytic subset $S$ of Baire space $\mathbb N^{\mathbb N}$, the alternating game with moves in $\mathbb N$ and payoff $S$ is determined. This is conditional on measurability of $\kappa$; it makes no assertion that such a cardinal exists.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, Theorem 6G.7, p. 285; measurable cardinals and its partition hypothesis, pp. 280–284.
- [`MathlibExt.SetTheory.DeterminacyWanted.determined_of_analyticSet_of_isMeasurable`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/WantedExt/SetTheory/Determinacy/BorelDeterminacyWanted.lean#L57).

## Informally uses

- [Gale–Stewart theorem, open case](../gale-stewart-games/determined-of-is-open.md): in Martin's proof player II makes auxiliary moves in the measurable cardinal (Moschovakis, proof of 6G.7, p. 285), and the analytic set is replaced by an open set of plays on this larger set of moves, determined by the Gale–Stewart theorem (Moschovakis, p. 285; Woodin, *The continuum hypothesis, Part I*, Notices AMS 48 (2001) 567–576, p. 573).
