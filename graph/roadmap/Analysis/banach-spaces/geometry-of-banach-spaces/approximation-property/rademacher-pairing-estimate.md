# Rademacher pairing estimate for K-convexity

Let $X$ be a real Banach space, let $X^*$ be its space of continuous real linear functionals with the operator norm, and let $C$ be a real number with $C\ge 0$. The operator in the definition of $K$-convexity of $X$ extends with operator norm at most $C$ if and only if, for every integer $n\ge 1$ and every $x_1,\ldots,x_n\in X$,

$$
\left(\mathbb{E}\left\|\sum_{i=1}^n\varepsilon_i x_i\right\|_X^2\right)^{1/2}
\le C\sup\left\{\left|\sum_{i=1}^n x_i^*(x_i)\right| : x_1^*,\ldots,x_n^*\in X^*,\ \left(\mathbb{E}\left\|\sum_{i=1}^n\varepsilon_i x_i^*\right\|_{X^*}^2\right)^{1/2}\le 1\right\}.
$$

Both expectations are taken over the uniform probability measure on $\{-1,1\}^n$, with $\varepsilon_i$ the $i$-th coordinate sign.

## Depends on

- [K-convexity of a Banach space](k-convexity.md)

## Proof depends on

None.

## Sources

- G. Pisier, Semi-groupes holomorphes et K-convexité, Séminaire d’analyse fonctionnelle (École Polytechnique), 1980–1981, Exposé 2, §1, Proposition 1.3, p. II.3, https://www.numdam.org/item/SAF_1980-1981____A2_0.pdf
