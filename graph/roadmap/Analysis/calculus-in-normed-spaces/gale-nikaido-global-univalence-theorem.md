# Gale–Nikaido global univalence theorem for P-matrices

A real $n \times n$ matrix is a *$P$-matrix* if all of its principal minors are positive. Let $n \ge 1$ and let $R = \prod_{i=1}^n [a_i, b_i] \subseteq \mathbb{R}^n$ be a closed rectangular region, where $-\infty \le a_i < b_i \le \infty$ and an infinite endpoint is excluded from its interval. Let $F$ be a map from an open set containing $R$ to $\mathbb{R}^n$ that is differentiable at every point of $R$, with Jacobian matrix $DF(x)$ a $P$-matrix for every $x \in R$. Then $F$ is injective on $R$.

## Remarks

Local invertibility at every point does not imply global injectivity in general; the $P$-matrix condition on a rectangular region does. Its economic application is [uniqueness of equilibrium under a P-matrix Jacobian](../../Economics/general-equilibrium/gross-substitutes-and-price-adjustment/price-adjustment-and-uniqueness/gale-nikaido-uniqueness-of-equilibrium.md).

## Expansion

1. *Sign non-reversal.* A matrix $A$ is a $P$-matrix if and only if for every $x \ne 0$ there is an index $i$ with $x_i (A x)_i > 0$.
2. *Monotone lemma.* If $DF$ is a $P$-matrix on the rectangle $R$ and $a, x \in R$ satisfy $x \ge a$ and $F(x) \le F(a)$ coordinatewise, then $x = a$. This is proved by induction on $n$, restricting $F$ to faces of the rectangle and using that principal submatrices of a $P$-matrix are $P$-matrices.
3. *Reflection.* Suppose $F(a) = F(b)$ with $a \ne b$. Let $D$ be the diagonal matrix with $D_{ii} = -1$ when $b_i < a_i$ and $D_{ii} = 1$ otherwise. The map $G(y) = D F(D y)$ is defined on the rectangle $D R$, its Jacobian $D \, DF(D y) \, D$ has the same principal minors as $DF(D y)$, and $G(D a) = G(D b)$ with $D b \ge D a$, contradicting the lemma.

## Sources

- David Gale and Hukukane Nikaido, "The Jacobian matrix and global univalence of mappings", *Mathematische Annalen* 159(2):81–93, 1965, [doi:10.1007/bf01360282](https://doi.org/10.1007/bf01360282).
