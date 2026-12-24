# The root polynomial of a scaled subspace

Let $q$ be a prime power and let $k,n$ be integers with $2<k<n$. Put $F=\mathbb F_{q^n}$. For each $k$-dimensional $\mathbb F_q$-subspace $W$ of $F$, write

$$
P_W(X)=\prod_{w\in W}(X-w)\in F[X].
$$

Let $V$ be such a subspace and let $c\in F^\times$. Then $cV=\{cv:v\in V\}$ is also a $k$-dimensional $\mathbb F_q$-subspace of $F$. Its root polynomial satisfies

$$
P_{cV}(X)=c^{q^k}P_V(c^{-1}X),\qquad q^k=\lvert V\rvert.
$$

For $0\le j<k$, let $a_j\in F$ be the coefficient of $X^{q^j}$ in $P_V$. The coefficient formulas are

$$
\begin{aligned}
P_V(X)&=X^{q^k}+\sum_{j=0}^{k-1}a_j X^{q^j},\\
P_{cV}(X)&=X^{q^k}+\sum_{j=0}^{k-1}c^{q^k-q^j}a_j X^{q^j}.
\end{aligned}
$$

## Depends on

- [Subspace root polynomial](../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/subspace-root-polynomial/subspace-root-polynomial.md)
- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Field](../../rings-and-fields/field.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Substitution of one univariate polynomial into another](../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)

## Proof depends on

- [Multiplication by a nonzero field element on a subspace](scalar-bijection.md)
- [Extracting a common scalar from the root factors](scalar-factors.md)
- [Linearized form over a finite base field](../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/subspace-root-polynomial/subspace-root-polynomial-linearized.md)

## Sources

- [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic Subspace Codes*, IEEE Trans. Inform. Theory 62 (2016), 1157–1165][benSasson2016subspacev3]. In arXiv:1404.7739v3, §I, p. 1, cyclic shifts; §II, p. 2, standing range and exponent notation, p. 3, the product and notation around Lemma 2, and p. 5, Lemma 5 and its coefficient formula.

[benSasson2016subspacev3]: https://arxiv.org/pdf/1404.7739v3
