# Debreu additive separability theorem

Debreu proved that a continuous preference on a product of at least three essential connected factors is additively separable exactly when every group of factors is preferentially independent of the rest.

**Setting.** Let $X = X_1 \times \dots \times X_n$ with each $X_i$ a connected and separable topological space and $X$ carrying the product topology. Let $\succsim$ be a complete preorder on $X$ whose upper and lower contour sets are closed. Factor $i$ is *essential* if some change of the $i$-th coordinate alone produces a strict preference. A set $J$ of factors is *preferentially independent* if the induced ranking of the coordinates in $J$, holding the remaining coordinates fixed, does not depend on the fixed values.

**Theorem (Debreu 1960).** If at least three factors are essential and every subset of factors is preferentially independent, then there are continuous $u_i \colon X_i \to \mathbb{R}$ with

$$
x \succsim y \iff \sum_{i=1}^n u_i(x_i) \ge \sum_{i=1}^n u_i(y_i).
$$

Any other such family is $(\lambda u_i + \beta_i)_i$ with $\lambda > 0$ and real $\beta_i$.

**Remarks.** Inessential factors receive constant $u_i$. With exactly two essential factors, independence does not suffice and the Thomsen (hexagon) condition must be added.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Continuity on a connected separable space yields a continuous utility $U$ on $X$.
- Give inessential factors constant utility, and identify points of an essential factor that the ranking of that factor alone does not separate. Independence of all subsets, used with a third essential factor, then makes the indifference curves of every pair of essential factors form a hexagonal web (the Thomsen condition).
- With three or more essential factors the web theorem of Blaschke and Thomsen gives continuous additive coordinates, which assemble into $\sum_i u_i$; uniqueness comes from the rigidity of such webs.

## Sources

- [Debreu, G. (1960). Topological methods in cardinal utility theory. In Arrow, Karlin and Suppes (eds.), Mathematical Methods in the Social Sciences, 1959. Stanford University Press.](https://doi.org/10.1017/ccol052123736x.010)
