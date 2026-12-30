# Splitting with simple roots characterizes subspace polynomials

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Consider a polynomial over $F$ of the $q$-linearized form $L(X)=\sum_{j=0}^k a_j X^{q^j}$ with $a_j\in F$. Suppose $L$ is monic. Then $L$ is a subspace polynomial relative to $F$ if and only if it splits into linear factors over $F$ and each root has multiplicity one. Simple roots in a larger splitting field alone do not impose the splitting condition over this specified $F$.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md)
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md), for divisibility by $X^{q^n}-X$ in the specified polynomial ring.
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md), for vanishing of $X^Q-X$ on the field of cardinality $Q$.
- [A field with $p^m$ elements is a splitting field of $X^{p^m}-X$ over $\mathbb F_p$](../../../FieldTheory/finite-fields/structure-of-finite-fields/splitting-field-of-x-pow-q-sub-x.md), for splitting in $F[X]$ with $p$ prime, $q=p^e$ and $m=en$.
- [Double root criterion](../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md), since the derivative of $X^{q^n}-X$ is $-1$.
- [Unique factorization in polynomial rings](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md), for identifying the monic divisors of $X^{q^n}-X=\prod_{a\in F}(X-a)$ with products over subsets of $F$.

## Related results

- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/divisibility.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Definition 2(1)–(2), p. 3, giving the two equivalent conditions.
