# Selling disjoint groups of items with separate menus

Let one additive buyer's item values have independent laws $F_1,\ldots,F_n$ on $\mathbb{R}_+$, with joint law $F=\bigotimes_{i=1}^n F_i$. Partition the items into nonempty blocks $B_1,\ldots,B_k$ and write $F_{B_j}=\bigotimes_{i\in B_j}F_i$. In block $B_j$ offer a finite menu $M_j$ with $m_j$ entries besides its null entry. In each menu the buyer maximizes utility, choosing a higher payment when utilities tie.

The combined menu $M$ offers every combination of one entry from each block. It uses each chosen allocation on its own block and charges the sum of the prices. It contains the null entry, has at most $\prod_{j=1}^k(m_j+1)-1$ other entries, and earns

$$\mathrm{Rev}_M(F)=\sum_{j=1}^k \mathrm{Rev}_{M_j}(F_{B_j}).$$

## Proof sketch

The buyer's utility is the sum of the block utilities. A combination maximizes this sum exactly when every component maximizes its block utility. Among those combinations, the greatest total price is the sum of the greatest prices in the blocks. Thus the buyer's payment is the sum of the selected block payments at each type. Taking expectations gives the displayed identity. Counting all choices, including the choice of the null entry in every block, gives the size bound.

## Expansion

The paper applies this step to independent item values. As a derived observation, the same payment identity holds for a joint law with dependent values if each $F_{B_j}$ is replaced by its block marginal: the equality of payments holds at each type, and linearity of expectation needs no independence. This observation does not extend the separate-selling approximation theorem to dependent values.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, §3, proof of Theorem 1.3, pp. 299–300 (the compound menu for disjoint buckets, its number of entries, and its revenue by linearity of expectation); also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
