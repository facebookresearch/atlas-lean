# The Hilbert numerator after taking every r-th graded piece

Let $k$ be a field and $A=\bigoplus_{n\ge0}A_n$ a commutative standard graded $k$-algebra of Krull dimension $d$. Thus $A_0=k$ and finitely many elements of $A_1$ generate $A$ as a $k$-algebra. Suppose its Hilbert series is

$$H_A(t)=\sum_{n\ge0}(\dim_k A_n)t^n=\frac{\sum_{j=0}^{s}h_jt^j}{(1-t)^d}.$$

Fix an integer $r\ge1$. The $r$-th Veronese algebra $A^{\langle r\rangle}$ retains the components $A_{rn}$, using $n$ as the new degree of $A_{rn}$. For an integer $q$, let $C(r-1,d,q)$ count the ordered $d$-tuples with entries in $\{0,\ldots,r-1\}$ and sum $q$. This is zero when $q$ is outside the possible range. For $d=0$, the empty tuple contributes one at $q=0$ and zero otherwise.

Put $m=\max(s,d)$. With the same denominator, the new Hilbert series is

$$H_{A^{\langle r\rangle}}(t)=\sum_{n\ge0}(\dim_k A_{rn})t^n=\frac{\sum_{i=0}^{m}h_i^{\langle r\rangle}t^i}{(1-t)^d},\qquad h_i^{\langle r\rangle}=\sum_{j=0}^{s}h_j C(r-1,d,ir-j)\quad(0\le i\le m).$$

The upper index $m$ bounds the degree; its coefficient need not be nonzero.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Standard Graded Presentation](../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/finite-degree-one-presentations-of-graded-algebr/standard-graded-presentation.md), for a finite collection of degree-one algebra generators.
- [Krull dimension of a commutative semiring](../../../RingTheory/local-rings/krull-dimension/krull-dimension.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Hilbert Series](../../../RingTheory/syzygies-and-resolutions/multigraded-hilbert-series/hilbert-series.md), for the convention that each coefficient counts the dimension of a homogeneous piece; here the grading is by a single nonnegative integer.
- [Formal power series](../../../RingTheory/formal-power-series/README.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Weak composition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md), with the further bound of $r-1$ on each part.

## Proof depends on

- [Roots-of-unity filter](../../../NumberTheory/exponential-sums/roots-filter.md), applied coefficientwise to extract exponents divisible by $r$.
- [Primitive root of unity data](../../../LinearAlgebra/special-matrices/principal-minors-of-the-fourier-matrix/root-data.md), for a primitive complex root in the filter when $r\ge2$.
- [Weak composition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md), to count the terms of each degree in a product of $d$ finite geometric sums.

Brenti–Welker apply their formal-series transformation (Theorem 1.1) to the sequence of integer dimensions. The roots of unity used in its proof are taken in $\mathbb C$, not in the coefficient field $k$ of the algebra. Clearing the denominator in the filter produces the factor $(1+t+\cdots+t^{r-1})^d$; its coefficients give the bounded tuple counts.

## Expansion

Use Theorem 1.1 (arXiv:0712.2645v1, statement p. 2, proof p. 5) on the Hilbert series and identify the sampled coefficients with the regraded pieces, as in Corollary 1.2 (pp. 2–3). Include the empty-tuple case.

## Related results

- [Multigraded Hilbert–Serre theorem](../../../AlgebraicGeometry/not-yet-classified/hilbert-serre.md)
- [Hilbert polynomial of a finitely generated graded module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Sources

- Francesco Brenti and Volkmar Welker, [*The Veronese construction for formal power series and graded algebras*](https://doi.org/10.1016/j.aam.2009.01.001), *Advances in Applied Mathematics* **42** (2009). Locators in the authors’ [arXiv:0712.2645v1](https://arxiv.org/pdf/0712.2645v1): §1, p. 1 for standard grading, the Veronese algebra, and the Hilbert–Serre setting (Eisenbud, Chap. 10.4, as recalled there); bounded tuple convention and Theorem 1.1, p. 2; Corollary 1.2, pp. 2–3; formal-series proof in §2, p. 5.
