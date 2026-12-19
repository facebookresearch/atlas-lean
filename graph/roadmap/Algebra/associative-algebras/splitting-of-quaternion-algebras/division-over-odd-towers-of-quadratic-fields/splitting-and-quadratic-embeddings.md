# Splitting over global fields and quadratic embeddings

Let $F$ be a global field, a finite extension of $\mathbb Q$ or of $\mathbb F_p(t)$ for a prime $p$. Let $B$ be a quaternion algebra over $F$, that is, a central simple $F$-algebra of dimension four. Let $E/F$ be a finite separable extension. For a place $v$ of $F$ write $F_v$ for its completion, $B_v=B\otimes_F F_v$ and $E_v=E\otimes_F F_v$. Write $E_w$ for the completion at a place $w$ of $E$. A place $v$ is ramified in $B$ if $B_v$ is a division ring.

The following are equivalent:

1. $B\otimes_F E$ is isomorphic to $M_2(E)$ as an $E$-algebra.
2. For every place $w$ of $E$, the $E_w$-algebra $B\otimes_F E_w$ is isomorphic to $M_2(E_w)$.

If $[E:F]=2$, these conditions are also equivalent to each of the following:

3. There is an $F$-algebra embedding $E\hookrightarrow B$.
4. For every place $v$ of $F$ there is an $F_v$-algebra embedding $E_v\hookrightarrow B_v$.
5. At every place $v$ ramified in $B$, the algebra $E_v$ is a field, that is, $v$ does not split in $E$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- Places, completions, algebra embeddings and extension of scalars.
- [Matrix and division tests for a quaternion algebra](matrix-and-division-tests.md)
- [Splitting a division quaternion algebra over a local extension](splitting-over-a-local-extension.md)

## Proof depends on

- [Tensor products with a central simple algebra are simple](../../tensor-products-with-central-simple-algebras-are-simple.md)
- The center after extending scalars to a field (Voight, Proposition 7.5.3(a)) and preservation of dimension by extending a basis.
- The classification of quaternion algebras by their ramified places, in particular the local-global criterion for a matrix algebra.
- The equivalence between a quadratic splitting field and a quadratic subfield of a quaternion algebra, and the decomposition of a separable extension after completion.

## Expansion

Separate the local-global principle in Corollary 14.6.5 from the embedding criterion for quadratic extensions. In the quadratic case treat a product of two copies of the completed base field separately from a quadratic field extension, and use the local degree test at the ramified places.

## Sources

- John Voight, [*Quaternion algebras*](https://jvoight.github.io/quat-book-v1.0.5.pdf), stable post-publication version 1.0.5 (10 January 2024), Proposition 7.5.3, p. 104, Proposition 7.6.1, pp. 105–106, §14.4, (14.4.5) and its discussion, pp. 219–220, Definition 14.5.1, p. 222, Corollary 14.6.5, pp. 223–224, and Proposition 14.6.7 with proof, p. 224.
