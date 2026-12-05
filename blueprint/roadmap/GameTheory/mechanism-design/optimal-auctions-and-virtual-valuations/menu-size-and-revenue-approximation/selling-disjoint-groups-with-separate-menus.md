# Selling disjoint groups of items with separate menus

Let the items $[n]$ be partitioned into nonempty blocks $B_1, \dots, B_k$, and for each $j$ let $M_j$ be a finite menu for the items of $B_j$, with $m_j$ entries other than its null entry. The combined menu $M$ has one entry for each choice of an entry $e_j = (x^{(j)}; p_j) \in M_j$ for every $j$: it allocates each item of $B_j$ as $e_j$ does and charges $p_1 + \dots + p_k$. Then $M$ is a finite menu (it contains the null entry) of size at most $(m_1 + 1) \cdots (m_k + 1) - 1$, and for every probability distribution $F$ on $\mathbb{R}_+^n$,

$$\mathrm{Rev}_M(F) = \sum_{j=1}^k \mathrm{Rev}_{M_j}(F_j),$$

where $F_j$ is the marginal of $F$ on the values of the items of $B_j$, and each menu breaks ties in favor of a higher price. The values need not be independent.

## Proof sketch

A buyer's utility from a combined entry is the sum of her utilities from its components, each depending only on her values for one block. So the entries she prefers most are exactly the combinations of entries she prefers most in each $M_j$, and among these the highest total price is the sum of the highest prices in each block. Her payment is therefore the sum of her payments to the $M_j$, and taking expectations gives the revenue identity.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, §3, proof of Theorem 1.3 (the compound mechanism of separate IC and IR mechanisms for pairwise-disjoint sets of items, its revenue by linearity of expectation, and its menu count); also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
