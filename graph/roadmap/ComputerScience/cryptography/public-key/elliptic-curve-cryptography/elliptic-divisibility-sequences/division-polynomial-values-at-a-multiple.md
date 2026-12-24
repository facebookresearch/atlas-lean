# Division-polynomial values at a multiple of the point

Let $E$ be an elliptic curve over a field $K$, given by a Weierstrass equation. For an affine point $R\in E(K)$ and an integer $n$, write $W_{E,R}(n)=\psi_n(R)$ for the value at $R$ of the $n$-th division polynomial of that equation. Let $P\in E(K)$ and let $l$ be an integer such that neither $P$ nor $[l]P$ is the identity or a point of order $2$ or $3$. Then for every integer $n$

$$
W_{E,P}(nl)=W_{E,[l]P}(n)\,W_{E,P}(l)^{n^2}.
$$

## Depends on

- [The division-polynomial triple at `(x, y)`](../../../../../AlgebraicGeometry/not-yet-classified/smul-eval.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

None.

## Sources

- K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and Equivalent Hard Problems for Elliptic Divisibility Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), §2, Theorem 3, equation (2) for a $1\times1$ matrix $T=(l)$ (p. 312), written out in this form in the rank-one proof of Theorem 6 (p. 314); Definition 2 (p. 312) for the conditions on the points. The chapter credits Theorem 3 to Stange's earlier work and refers there for its proof.
