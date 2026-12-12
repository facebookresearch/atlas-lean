# Gale–Nikaido Global Univalence Theorem for P-Matrices

A differentiable map on a rectangle whose Jacobian is everywhere a $P$-matrix is injective. Local invertibility everywhere does not imply global injectivity in general; the $P$-matrix condition does. Applied to excess demand, it gives a global uniqueness criterion for competitive equilibrium.

## Statement

A real $n \times n$ matrix is a *$P$-matrix* if all of its principal minors are positive.

Let $\Omega = \prod_{i=1}^n [a_i, b_i] \subseteq \mathbb{R}^n$ be a closed rectangular region, where $-\infty \le a_i < b_i \le \infty$ and an infinite endpoint is excluded from its interval. Let $F$ be a map from an open set containing $\Omega$ to $\mathbb{R}^n$ that is differentiable at every point of $\Omega$, with Jacobian matrix $DF(x)$ a $P$-matrix for every $x \in \Omega$. Then $F$ is injective on $\Omega$.

**Corollary (uniqueness of equilibrium).** Let $\omega$ be an endowment profile of a [smooth regular exchange economy](smooth-regular-exchange-economy.md). If $-J_\omega(\hat{p}, 1)$ is a $P$-matrix for every $\hat{p} \in \mathbb{R}^{\ell - 1}_{++}$, then $\omega$ has at most one equilibrium price.

## Depends on

- [Smooth Regular Exchange Economy](smooth-regular-exchange-economy.md)

## Proof depends on

- [Smooth Regular Exchange Economy](smooth-regular-exchange-economy.md)

## Expansion

1. *Sign non-reversal.* A matrix $A$ is a $P$-matrix if and only if for every $x \ne 0$ there is an index $i$ with $x_i (A x)_i > 0$.
2. *Monotone lemma.* If $DF$ is a $P$-matrix on the rectangle $\Omega$ and $a, x \in \Omega$ satisfy $x \ge a$ and $F(x) \le F(a)$ coordinatewise, then $x = a$. This is proved by induction on $n$, restricting $F$ to faces of the rectangle and using that principal submatrices of a $P$-matrix are $P$-matrices.
3. *Reflection.* Suppose $F(a) = F(b)$ with $a \ne b$. Let $D$ be the diagonal matrix with $D_{ii} = -1$ when $b_i < a_i$ and $D_{ii} = 1$ otherwise. The map $G(y) = D F(D y)$ is defined on the rectangle $D \Omega$, its Jacobian $D \, DF(D y) \, D$ has the same principal minors as $DF(D y)$, and $G(D a) = G(D b)$ with $D b \ge D a$, contradicting the lemma.
4. *Corollary.* Write $\hat{Z}(\hat{p})$ for the first $\ell - 1$ coordinates of $Z_\omega(\hat{p}, 1)$; its Jacobian is $J_\omega(\hat{p}, 1)$, so $-\hat{Z}$ has a $P$-matrix Jacobian on each closed cube $[1/k, k]^{\ell - 1}$ and is injective on their union $\mathbb{R}^{\ell - 1}_{++}$. By Walras's law, equilibrium prices in $S$ correspond bijectively to zeros of $\hat{Z}$, so there is at most one.

## Sources

- David Gale and Hukukane Nikaido, "The Jacobian matrix and global univalence of mappings", *Mathematische Annalen* 159(2):81–93, 1965, [doi:10.1007/bf01360282](https://doi.org/10.1007/bf01360282).
