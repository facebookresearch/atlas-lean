# Multiproduct Bertrand–Nash markup pricing in BLP equilibrium

In a differentiated-product Bertrand–Nash pricing equilibrium with multiproduct firms, equilibrium price–cost markups satisfy a matrix generalization of the Lerner rule determined by the Hadamard product of the ownership matrix and the demand Jacobian.

Consider $F$ multiproduct firms partitioning the $J$ inside products of a [BLP demand model](random-coefficients-logit-demand-model.md) into disjoint portfolios $\mathcal{J}_f$, with constant marginal costs $mc_j > 0$, market size $M > 0$, and firm profit $\Pi_f(p) = M \sum_{j \in \mathcal{J}_f} (p_j - mc_j) s_j(p)$. Define the $J \times J$ **ownership matrix** $\Omega_{jk} = \mathbf{1}\{\exists f : j, k \in \mathcal{J}_f\}$ and the share-price Jacobian $(S_p)_{jk} = \partial s_j(p) / \partial p_k$.

**Theorem (Berry–Levinsohn–Pakes 1995, Equations (3.4)–(3.5)).** At any interior pure-strategy Bertrand–Nash price equilibrium $p^* \in \mathbb{R}_{++}^J$, the first-order conditions take the vector form

$$
s(p^*) + \bigl(\Omega \odot S_p(p^*)^\top\bigr)(p^* - mc) = 0,
$$

where $\odot$ denotes the entrywise (Hadamard) product. Whenever the ownership-adjusted response matrix $\Delta(p^*) = -\Omega \odot S_p(p^*)^\top$ is nonsingular, equilibrium markups are uniquely determined by

$$
p^* - mc = \Delta(p^*)^{-1} s(p^*),
$$

reducing to the classical scalar Lerner rule when every firm sells a single product ($\Omega = I_J$).

**Proof sketch.** Differentiating $\Pi_f(p) / M$ with respect to $p_j$ ($j \in \mathcal{J}_f$) gives

$$
s_j(p^*) + \sum_{k \in \mathcal{J}_f} (p_k^* - mc_k) \frac{\partial s_k}{\partial p_j}(p^*) = 0.
$$

Rewriting the sum over $k \in \mathcal{J}_f$ using $\Omega_{jk}$ stacks the $J$ first-order conditions into $s(p^*) - \Delta(p^*)(p^* - mc) = 0$; inverting $\Delta(p^*)$ yields the markup vector.

## Depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)

## Proof depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)

## Sources

- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Section 3 (Equations (3.1)–(3.5), pp. 853–855).
