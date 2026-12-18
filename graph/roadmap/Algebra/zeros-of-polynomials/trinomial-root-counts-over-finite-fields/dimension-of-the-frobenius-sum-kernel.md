# Dimension of the kernel of the Frobenius sum

Let $p$ be an odd prime, $k\ge 1$ an integer and $E=\mathbb F_{p^{2k}}$. Write $F$ for the subfield of $E$ with $p^k$ elements. Let $T:E\to E$ be given by $T(x)=x^{p^k}+x$. The $F$-subspace $\ker T=\{x\in E:T(x)=0\}$ has dimension one over $F$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Subfields of a finite field and divisors of the extension degree](../../../FieldTheory/finite-fields/structure-of-finite-fields/subfields-correspond-to-divisors.md)
- [Degree of a field extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [The Frobenius sum on a quadratic extension](frobenius-plus-identity.md)
- [Submodule](../../modules/submodule.md)

## Proof depends on

- [A nonzero element in the kernel of the Frobenius sum](nonzero-element-in-the-frobenius-sum-kernel.md)
- [Strict dimension bound for nested subspaces](strict-dimension-bound-for-subspaces.md), for both strict inclusions $\{0\}\subsetneq\ker T\subsetneq E$.
- [Every subspace of a finite-dimensional space is finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional-submodule.md)
- [Size of a finite vector space](size-of-a-finite-vector-space.md), for the ambient dimension $\dim_F E=2$ from $|E|=|F|^2$.

## Sources

- V. Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §13.5, Example 13.31 and Theorem 13.28, pp. 374–375 (cardinality and dimension of a kernel); §19.4, pp. 518–519, trace formula and Theorem 19.18 (the quadratic trace onto the base field).
- Z. Kelley and S. W. Owen, [*Estimating the number of roots of trinomials over finite fields*](https://arxiv.org/pdf/1510.01758v4), arXiv:1510.01758v4, proof of Theorem 1.3, p. 6.
- Journal edition: [*Journal of Symbolic Computation* **79**, Part 1 (2017), 108–118](https://doi.org/10.1016/j.jsc.2016.08.008) (not read; unverified).
