# A trinomial attaining the bound over square fields of odd characteristic

Let $p$ be an odd prime and $k\geq 1$ an integer. In the field $E=\mathbb F_{p^{2k}}$, the trinomial

$$X^{p^k}+X-2$$

has exactly $p^k$ distinct roots. They are all nonzero. Its two positive exponents are $p^k$ and $1$, so $\delta=1$ in the coset bound; the root count attains that bound for this family.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [A coset bound for the roots of a finite-field trinomial](coset-bound.md)

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §4, for the subfield $F=\mathbb F_{p^k}$ of $E$, the extension degree two and the $F$-automorphism $x\mapsto x^{p^k}$.
- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the nonzero solutions of the binomial $x^{p^k}+x=0$ in the proof on v4 p. 6.
- [Every subspace of a finite-dimensional space is finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional-submodule.md), applied to the kernel over the finite field $F$.
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md), for bounding an independent family by the dimension of $E$ over $F$. The kernel is nonzero and proper in this two-dimensional space, so its dimension is one.
- [Strict dimension bound for nested subspaces](strict-dimension-bound-for-subspaces.md)
- [Size of a finite vector space](size-of-a-finite-vector-space.md)
- [Translation between an additive fiber and the kernel](additive-fiber-and-kernel.md)
- In the proof of Theorem 1.3 (v4, p. 6), $T(x)=x^{p^k}+x$ is $F$-linear and has a nonzero kernel. Since $T(1)=2\ne0$, the kernel is proper. A one-dimensional $F$-space has $p^k$ elements; the fiber $T^{-1}(2)=1+\ker T$ has just as many.

## Expansion

Formalize the exact root count by identifying the fiber of the linear map in Kelley–Owen, Theorem 1.3 (v4, statement p. 2, proof p. 6).

## Related results

- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)

## Sources

- Zander Kelley and Sean W. Owen, [*Estimating the number of roots of trinomials over finite fields*](https://doi.org/10.1016/j.jsc.2016.08.008), *Journal of Symbolic Computation* 79, Part 1 (2017), 108–118. Locators in the authors’ [arXiv:1510.01758v4](https://arxiv.org/abs/1510.01758v4): Theorem 1.3 and the discussion of sharpness following Theorem 1.2, p. 2; proof of Theorem 1.3, p. 6.
