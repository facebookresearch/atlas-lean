# The gap between the two highest nonzero Frobenius exponents

Let $q$ be a prime power, let $2<k<n$, and let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$. Write

$$P_V(X)=X^{q^k}+\sum_{j=0}^{i} a_j X^{q^j},\qquad 0\leq i<k,\quad a_i\ne0.$$

The **coefficient gap** of $V$ is $k-i$. It measures the difference between the two *indices* of the highest nonzero terms, not the difference $q^k-q^i$ of the ordinary exponents.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [The coefficient of the linear term tests simplicity](linear-coefficient-criterion.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

None; this is a definition.

## Expansion

[Subfield linearity restricts the possible indices](subfield-linearity-gap.md), and [the two gaps bound the intersection of subspaces of unequal dimensions](unequal-dimension-gap-bound.md). For a general subspace, one still has to determine which nonleading coefficients of its root polynomial vanish to identify the largest index with a nonzero coefficient.

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Definition 3 and its introductory sentence, p. 4.
