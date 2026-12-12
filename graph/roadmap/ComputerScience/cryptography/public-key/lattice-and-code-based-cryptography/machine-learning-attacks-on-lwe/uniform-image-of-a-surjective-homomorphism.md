# A surjective homomorphism of finite abelian groups preserves the uniform distribution

Let $G$ and $H$ be finite abelian groups, and let $f:G\to H$ be a surjective group homomorphism. If $X$ is a random variable with $\Pr[X=g]=1/|G|$ for every $g\in G$, then $f(X)$ is uniform on $H$: for every $h\in H$,

$$
\Pr[f(X)=h]=\frac{1}{|H|}.
$$

## Proof sketch

Shoup observes that each fibre of $f$ is a coset of its kernel. These cosets all have the same size, and surjectivity makes every fibre nonempty. Thus each $h\in H$ receives the same probability; the probabilities sum to one.

## Depends on

- [Group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [The law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [The correspondence between kernel cosets and image elements](../../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Counting a finite group by its cosets](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Maps with equal-sized fibres preserve the uniform distribution](../../security-of-diffie-hellman-key-exchange/is-uniform-kdf-of-card-fiber.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*, version 2, §8.3, Theorems 8.4–8.5, p. 223](https://shoup.net/ntb/ntb-v2.pdf#page=241). The proof of Theorem 8.5 cites Theorems 6.19 and 6.14 for the facts about kernel cosets.
