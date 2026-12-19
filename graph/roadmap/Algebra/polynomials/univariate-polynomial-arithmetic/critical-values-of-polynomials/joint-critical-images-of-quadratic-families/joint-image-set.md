# Joint image set of the critical values

Let $q$ be an odd prime power. For an integer $r\ge1$, take distinct monic quadratics $f_i(X)=(X-b_i)^2+c_i$ over $\mathbb F_q$, with $1\le i\le r$ and $b_i,c_i\in\mathbb F_q$. The critical point of $f_i$ is $b_i$ and its critical value is $c_i$.

For a word $w=(i_1,\ldots,i_n)$ on $\{1,\ldots,r\}$ put $F_w=f_{i_1}\circ\cdots\circ f_{i_n}$, with the first letter outermost. Indices may repeat. Set $F_{\varnothing}(X)=X$ for the empty word. The joint image set is

$$
J=\{F_w(c_j):1\le j\le r,\ w\text{ a word of length }n\ge0\}.
$$

In particular the initial values belong to $J$. Equal field elements are counted only once.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../functional-decomposition-of-polynomials/composition.md)
- [Finitely many critical values](../finite-set-of-critical-value.md)

## Proof depends on

None.

## Sources

- D. R. Heath-Brown and G. Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb/files/s02870v881), accepted manuscript, §1, (1), p. 2, and Theorem 3, p. 3; §3, definition of $J$ after the proof of Lemma 2, p. 7. The [Oxford record](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb) identifies this file as the accepted manuscript and dates acceptance to 31 July 2017 (record read 19 December 2026).
