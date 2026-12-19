# Field embeddings into a real closed field parametrize extending orders

Let $P$ be the cone of nonnegative elements for an order on a field $K$. Let $L/K$ be algebraic, let $R$ be a real closed field, and fix an order-preserving embedding $\varphi:K\to R$. Write $R^2=\{r^2:r\in R\}$, including zero; this is the nonnegative cone of $R$.

Consider all field embeddings $\psi:L\to R$ that agree with $\varphi$ on $K$. The following assignment is a bijection from these embeddings to the nonnegative cones of the field orders on $L$ extending $P$:

$$\psi\longmapsto\{u\in L:\psi(u)\in R^2\}.$$

No order on $L$ is chosen in advance. Each cone in the target intersects $K$ in $P$. The bijection does not require $L/K$ to be finite, or $R$ to be algebraic over $\varphi(K)$.

## Depends on

- [Field](../../field.md)
- [Subfield](../../subfield.md), for identifying a field with its image under an embedding.
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../../../RingTheory/integral-extensions/integral-extension.md), specialized to algebraicity over a field: each element satisfies a nonzero polynomial over the base.
- [Maximal proper preorderings of a field](../maximal-preorderings.md), for the description of a field order by its nonnegative cone.
- [Extending a prescribed order to a field extension](../order-extension-to-a-field.md), for what it means for an order to restrict to the specified order on the base.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Maximal proper preorderings of a field](../maximal-preorderings.md), for identifying an order by its cone.
- [Extending a prescribed order to a field extension](../order-extension-to-a-field.md), to check that the pulled-back order agrees with the base order.

## Expansion

Supply the square-cone description of the order on a real closed field and the unique ordered extension of a base embedding for each fixed order on $L$ (Theorem 1.7.5), the two inputs to Theorem 1.7.8.

## Related results

- [Extending an ordered field embedding to an algebraic ordered extension](https://github.com/facebookresearch/atlas-lean/blob/1a678f3d7b1d7fe59ca17ba5c7d38f20dd2d6eef/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/real-closures-of-an-ordered-field/extending-an-ordered-embedding.md), for the unique embedding once the order on the source has been fixed.
- [Real closed field](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [Nonnegative elements are exactly the squares](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Theorem 1.7.8 and proof, printed p. 30; Theorem 1.7.5, p. 29, is the ordered-embedding input.
