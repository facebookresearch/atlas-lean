# Levels and Pythagoras numbers of a valuation ring

Let $A$ be a valuation ring in which $2$ is a unit. Let $K=\operatorname{Frac}(A)$ be its fraction field, let $\mathfrak m$ be its maximal ideal, and let $k=A/\mathfrak m$ be its residue field. For each $R\in\{A,K,k\}$, write $s(R)$ for the least positive integer $n$ such that $-1$ is a sum of $n$ squares in $R$, and $p(R)$ for the least positive integer $n$ such that every finite sum of squares in $R$ is a sum of $n$ squares in $R$. Use $\infty$ when the corresponding minimum does not exist. Then

$$
s(k)\leq s(A)=s(K),\qquad p(k)\leq p(A)=p(K).
$$

The valuation need not be discrete or Henselian.

## Depends on

- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Integral domain](../domain.md)
- [Field](../field.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Level of a field or ring](level.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [Sums of a fixed number of squares descend to a valuation ring](fixed-length-sums-of-squares-descent.md)
- [Level cannot increase along a ring homomorphism](level-under-maps.md)
- [The Pythagoras number under quotient and localization](quotients-and-localizations.md)

## Proof

For every positive integer $n$, $-1$ is a sum of $n$ squares in $A$ if and only if it is one in $K$, by descent of sums of squares. Thus $s(A)=s(K)$, including when the level is infinite.

Localization gives $p(K)\leq p(A)$. If $p(K)$ is finite, every finite sum of squares in $A$ is a sum of $p(K)$ squares in $K$, and descent gives a representation of the same length in $A$. Thus $p(A)\leq p(K)$. If $p(K)=\infty$, the localization inequality already forces $p(A)=\infty$. Finally, the quotient map $A\to k$ gives both residue-field inequalities.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/html/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, §2, (2.2)(4), p. 4, gives both comparisons; (2.2)(2) gives the map and localization inequalities.
