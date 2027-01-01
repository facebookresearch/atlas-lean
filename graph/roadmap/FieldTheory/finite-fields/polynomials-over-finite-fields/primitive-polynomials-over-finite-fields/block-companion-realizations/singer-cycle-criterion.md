# Singer cycles and primitive characteristic polynomials

Let $q$ be a prime power, $d\ge 1$ an integer and $A$ an invertible $d\times d$ matrix over $\mathbb F_q$. Write $\chi_A(X)=\det(XI_d-A)$. A **Singer cycle** in $\mathrm{GL}_d(\mathbb F_q)$ is a matrix of multiplicative order $q^d-1$. A degree-$d$ polynomial is **primitive** if it is the minimal polynomial over $\mathbb F_q$ of a generator of $\mathbb F_{q^d}^{\times}$.

Then $A$ is a Singer cycle if and only if $\chi_A$ is primitive.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Order of the general linear group over a finite field](../../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md), for the group of invertible matrices.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for the characteristic polynomial as a formal determinant.
- [Primitive polynomial over a finite field](../is-primitive-polynomial.md)
- [Minimal polynomial of an algebraic element](../../../../extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md)

## Proof depends on

- [Divisibility for finite square matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/the-minimal-polynomial-divides-the-characteristi/divisibility-for-finite-square-matrices.md), for divisibility of $\chi_A$ by the minimal polynomial of $A$.
- [Primitive polynomials are irreducible](../irreducible.md)
- [Order of the root of a primitive polynomial](../root-order-of.md)

## Expansion

For a monic $h\in\mathbb F_q[X]$ of degree $r\ge 1$ with $h(0)\ne 0$, bound the least positive $e$ with $h\mid X^e-1$ by $q^r-1$ and characterize equality by primitivity. Relate this least exponent for the minimal polynomial of $A$ to the order of $A$.

## Sources

- Sudhir R. Ghorpade, Sartaj Ul Hasan and Meena Kumari, [*Primitive polynomials, Singer cycles, and word-oriented linear feedback shift registers*](https://arxiv.org/pdf/0904.1331v2), *Designs, Codes and Cryptography* **58** (2011), no. 2, 123–134. In arXiv:0904.1331v2, see §1, p. 1, for polynomial order, Proposition 2.1, p. 3, for the generator characterization, and Proposition 3.1, (4) and the definition immediately after its proof, p. 4, for the criterion.
