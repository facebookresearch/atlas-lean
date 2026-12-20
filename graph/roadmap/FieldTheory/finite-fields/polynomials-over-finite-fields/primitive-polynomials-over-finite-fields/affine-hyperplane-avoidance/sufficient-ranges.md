# The Fernandes–Reis sufficient ranges for a primitive element outside affine hyperplanes in general position

Fix a prime power $q$ and an integer $n\ge 2$. Regard $E=\mathbb F_{q^n}$ as a vector space of dimension $n$ over $\mathbb F_q$. Let $A_1,\ldots,A_n$ be **exactly $n$ distinct affine hyperplanes** of this vector space. Assume general position: for every $k$ from $1$ through $n$, any $k$ of the hyperplanes meet in a nonempty affine space of dimension $n-k$ over $\mathbb F_q$. In particular, the intersection of all $n$ is a single point.

**Theorem 1.1 (Fernandes–Reis).** There is an element

$$
\alpha\in E\setminus(A_1\cup\cdots\cup A_n)
$$

that generates the multiplicative group $E^\times$ whenever one of the following conditions holds:

1. $q\ge 16$;
2. $q=13$ and $n\ne 4$;
3. $q=11$ and $n\notin\{4,6,12\}$;
4. $q\in\{7,8,9\}$ and $n$ is sufficiently large for that $q$.

Thus a single nonzero $\alpha$ of order $q^n-1$ avoids every $A_i$. The ranges are sufficient; an omitted pair is not asserted to be a counterexample.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the finite fields. The [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) is taken in $E^\times$, which has $q^n-1$ elements; here *primitive* means multiplicative order $q^n-1$, not just generation as a field extension. This is the same order condition as in [Order of the root of a primitive polynomial](../root-order-of.md).
- A [Submodule](../../../../../Algebra/modules/submodule.md) of $E$ over $\mathbb F_q$ is a linear subspace; in a [Hyperplane arrangement](../../../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md) in this vector space, each hyperplane is a translate of a codimension-one subspace, and the affine dimension of a nonempty intersection is the dimension of its direction subspace.

## Proof depends on

- Inclusion–exclusion expresses the sum of a nontrivial multiplicative character on the complement in terms of sums on the intersections, to which Lemma 2.3 applies in their prescribed dimensions (Theorem 3.1, v1, pp. 4–5).
- Summing the primitive-element indicator of Lemma 2.1, which weights characters by their orders using the [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), yields the lower bound of Theorem 3.2 for the number of generators in the complement (v1, pp. 3, 5–6).
- In §3.1 the authors use estimates for the number of squarefree divisors of $q^n-1$ to obtain positivity for large $n$ and use explicit inequalities and finite computations for the remaining cases covered by the theorem (v1, pp. 6–7).

## Expansion

Represent the complement by simultaneous nonmembership in the $n$ hyperplanes, and use positivity of the primitive-element count in each stated range.

## Related results

- [Existence of primitive 1-normal elements by extension degree](https://github.com/facebookresearch/atlas-lean/blob/4e9e2d78b61718c7c80d99ae15e2a190707f38e6/graph/roadmap/FieldTheory/finite-fields/primitive-polynomials-over-finite-fields/primitive-one-normal-elements/existence-by-extension-degree.md) asks instead that the Frobenius conjugates span a hyperplane; it does not prescribe hyperplanes for the element to avoid.

## Sources

- Arthur Fernandes and Lucas Reis, *On primitive elements of finite fields avoiding affine hyperplanes*, *Finite Fields and Their Applications* **76** (2021), article 101911. DOI: `10.1016/j.ffa.2021.101911`. Locators for [arXiv:2104.10251v1](https://arxiv.org/pdf/2104.10251v1): general position and Theorem 1.1, p. 2; Lemmas 2.1 and 2.3, pp. 3–4; Theorems 3.1 and 3.2, pp. 4–6; §3.1, pp. 6–7.
