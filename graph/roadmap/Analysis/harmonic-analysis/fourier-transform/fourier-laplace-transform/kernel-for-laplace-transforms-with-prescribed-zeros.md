# Projected kernel for Laplace transforms with prescribed zeros

For $f\in L^2(0,\infty;\mathbb C)$ let $F$ be its Laplace transform on $\operatorname{Re}s>0$. Let $a_1,\dots,a_m$ be distinct points of this half-plane, let $d_1,\dots,d_m$ be positive integers, and let

$$
S=\{f\in L^2(0,\infty;\mathbb C):F^{(k)}(a_j)=0\text{ for }1\le j\le m,\ 0\le k<d_j\},\qquad B(s)=\prod_{j=1}^m\Bigl(\frac{s-a_j}{s+\overline{a_j}}\Bigr)^{d_j}.
$$

Then $S$ is the orthogonal complement of the span $T$ of the functions $t^ke^{-\overline{a_j}t}$ with $1\le j\le m$ and $0\le k<d_j$. Let $\operatorname{Re}z>0$, and let $r_z$ be the orthogonal projection of the function $e^{-\bar zt}$ onto $S$. Then $F(z)=\langle r_z,f\rangle$ for all $f\in S$. The function $r_z$ differs from $e^{-\bar zt}$ by an element of $T$, its Laplace transform is

$$
R_z(s)=\frac{\overline{B(z)}\,B(s)}{s+\bar z},\qquad\text{and}\qquad\|r_z\|_2^2=\frac{|B(z)|^2}{2\operatorname{Re}z} .
$$

For $m=0$ one has $S=L^2(0,\infty;\mathbb C)$, $T=0$ and $B=1$.

## Depends on

- [Laplace transform of square-integrable inputs](../../integral-transforms/laplace-transform/laplace-transform-of-square-integrable-inputs.md)
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [Laplace transform of square-integrable inputs](../../integral-transforms/laplace-transform/laplace-transform-of-square-integrable-inputs.md), for the derivatives of $F$ as inner products, which makes the evaluations $f\mapsto F^{(k)}(a_j)$ continuous and $S$ closed, and for the transforms of the functions in $T$
- [Partial fraction decomposition over $\mathbb{C}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md), for $R_z$

## Expansion

Compare the kernel with the kernel of a closed subspace in the book cited below, and look for a published form for prescribed zeros.

## Sources

- J. R. Partington, *Nearly Invariant Subspaces and their Applications*, Cambridge University Press, 2026, §1.1, (1.8)–(1.9), p. 5: background, for the evaluation kernel and the kernel of a closed subspace.
- The statement for prescribed zeros and its proof are derived here.
