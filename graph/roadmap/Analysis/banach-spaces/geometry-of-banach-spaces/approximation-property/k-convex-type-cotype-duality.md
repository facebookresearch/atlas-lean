# Type–cotype duality for a K-convex Banach space

Let $X$ be a real $K$-convex Banach space and let $X^*$ be its continuous real dual, with norm $\|x^*\|=\sup_{\|x\|\le 1}|x^*(x)|$. For $1<p\le 2$, put $p'=p/(p-1)$. Then $X$ has Rademacher type $p$ if and only if $X^*$ has Rademacher cotype $p'$. In the $L^2$ convention, type $p$ means that some finite $T\ge 0$ satisfies

$$
\left(\mathbb{E}\left\|\sum_{i=1}^n\varepsilon_i x_i\right\|^2\right)^{1/2}\le T\left(\sum_{i=1}^n\|x_i\|^p\right)^{1/p}
$$

for all integers $n\ge 1$ and all $x_1,\ldots,x_n\in X$. Cotype $p'$ means that some finite $C\ge 0$ satisfies

$$
\left(\sum_{i=1}^n\|x_i^*\|^{p'}\right)^{1/p'}\le C\left(\mathbb{E}\left\|\sum_{i=1}^n\varepsilon_i x_i^*\right\|^2\right)^{1/2}
$$

for all integers $n\ge 1$ and all $x_1^*,\ldots,x_n^*\in X^*$. In both inequalities the $\varepsilon_i$ are independent uniform signs.

## Depends on

- [K-convexity of a Banach space](k-convexity.md)
- [Rademacher type of a Banach space](../rademacher-type-and-cotype/has-type.md)
- [Rademacher cotype of a Banach space](../rademacher-type-and-cotype/has-cotype.md)

## Proof depends on

- [Rademacher pairing estimate for K-convexity](rademacher-pairing-estimate.md)

## Sources

- G. Pisier, Semi-groupes holomorphes et K-convexité, Séminaire d’analyse fonctionnelle (École Polytechnique), 1980–1981, Exposé 2, §1, Proposition 1.4, p. II.3, https://www.numdam.org/item/SAF_1980-1981____A2_0.pdf
