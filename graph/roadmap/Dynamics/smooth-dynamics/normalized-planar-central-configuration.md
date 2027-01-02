# Normalized planar central configuration

Fix an integer $n\ge 2$ and positive real masses $m_1,\ldots,m_n$. Let $q_i=(x_i,y_i)\in\mathbb R^2$ be the position of body $i$, and put $r_{ij}=\lVert q_i-q_j\rVert$.

A **normalized planar central configuration** is a tuple $(q_1,\ldots,q_n)$ with $r_{ij}>0$ for $i\ne j$, satisfying $y_1=y_2$ and

$$
q_i=\sum_{\substack{1\le j\le n\\ j\ne i}}\frac{m_j}{r_{ij}^3}(q_i-q_j)\qquad (1\le i\le n).
$$

The central configuration multiplier is fixed at $1$. The line through the first two bodies is horizontal, with no condition on which of the two is farther to the right.

## Depends on

- [Euclidean plane](entropy-dimension-and-lyapunov-exponents/euc-plane.md)
- [Mutual distances](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/r.md)
- [Configurations without collisions](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/without-collisions.md)
- [Sum over a finite set](../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

## Sources

- Alain Albouy and Vadim Kaloshin, *Finiteness of central configurations of five bodies in the plane*, Annals of Mathematics 176 (2012), 535–588, [§1, equations (1)–(2) and Definition 1, pp. 535–536](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n1-p10-p.pdf#page=1).
