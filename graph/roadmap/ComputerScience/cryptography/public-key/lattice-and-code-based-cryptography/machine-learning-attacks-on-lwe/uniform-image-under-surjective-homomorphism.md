# Uniform images under surjective homomorphisms of finite abelian groups

Let $G$ and $H$ be finite abelian groups and let $f:G\to H$ be a surjective group homomorphism. On a finite probability space, let $X$ have the uniform law on $G$.

Then $f(X)$ has the uniform law on $H$: for each $h\in H$,

$$
\Pr[f(X)=h]=\frac{1}{|H|}.
$$

## Depends on

- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Kernel of a homomorphism from a group](../../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Equality criterion for left cosets of a subgroup](../../../../../GroupTheory/group-basics/left-coset-equality-criterion.md)
- The description of nonempty fibres as kernel cosets and the equality of coset sizes (Shoup, Theorems 6.19 and 6.14).
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Functions with equal fibres are uniform key-derivation functions](../../security-of-diffie-hellman-key-exchange/is-uniform-kdf-of-card-fiber.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), second edition, author's Version 2 PDF of 16 June 2008, which the author's site says corresponds to the second print edition published by Cambridge University Press; §8.1, p. 207 (finite sample space), §8.3, Theorem 8.5 and its proof, p. 223. The proof uses Theorem 8.4 on the same page and Theorems 6.19(v)–(vi), p. 145, and 6.14, p. 139. Cambridge University Press print edition (not read; unverified).
