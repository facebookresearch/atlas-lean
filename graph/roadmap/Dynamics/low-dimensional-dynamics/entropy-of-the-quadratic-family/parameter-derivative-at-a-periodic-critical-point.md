# Parameter derivative of the quadratic family at a periodic critical point

1. Let $c\in\mathbb C$ and $P(z)=z^2+c$. Suppose that $0$ is periodic under $P$ with least period $n\ge1$, and let $c_k=P^k(0)$, so that $c_1=c$, $c_n=0$ and $c_k\ne0$ for $1\le k<n$. Then

    $$
    \sum_{k=0}^{n-1}\frac{t^k}{\prod_{j=1}^k 2c_j}\ne0\qquad\text{for all }t\in\mathbb C\text{ with }|t|\le1 .
    $$

    If $c$ is real, the sum for $t=1$ is positive.
2. For $0<a\le2$ let $Q_a(x)=1-ax^2$ and $x_k(a)=Q_a^k(0)$. Suppose that, for some $n\ge1$, $x_n(a)=0$ and $x_j(a)\ne0$ for $1\le j<n$. Then the derivative of $x_n$ with respect to the parameter at $a$ is not $0$, and it has the sign $(-1)^r$, where $r$ is the number of the $j$ with $1\le j<n$ and $x_j(a)>0$.

The sign in item 2 is the sign of the derivative of $Q_a^{n-1}$ at the critical value $1$.

## Depends on

None.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), for the two branches of $P^{-1}$ and the area
- [Multiplicative matrix determinant lemma for invertible matrices](../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md)

## Expansion

Compare the statement with the transversality results in the cited articles.

## Sources

- M. Tsujii, *A simple proof for monotonicity of entropy in the quadratic family*, Ergodic Theory and Dynamical Systems 20 (2000), 925–933 (not read; unverified): background, for the use of a transfer operator.
- J. Milnor and W. Thurston, *On iterated maps of the interval*, in: Dynamical Systems, Lecture Notes in Mathematics 1342, Springer, 1988, 465–563 (not read; unverified): background, for the monotonicity of the entropy in the quadratic family.
The statement in this form and its proof are derived here.
