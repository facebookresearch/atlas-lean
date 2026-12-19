# Counting embeddings at infinite separable degree

Let $E/F$ be an algebraic extension, and let $\kappa$ be the dimension over $F$ of the subfield of elements of $E$ separable over $F$. The number of $F$-embeddings of $E$ into an algebraic closure of $E$ is $\kappa$ if $\kappa$ is finite and $2^\kappa$ if $\kappa$ is infinite. These embeddings need not be automorphisms of $E$.

## Idea

Only the separable part of $E$ matters: an element of $E$ that is purely inseparable over the separable subfield has exactly one possible image once the separable subfield is placed, so passing to that subfield keeps the count. In finite separable degree the count equals the degree; in infinite separable degree $\kappa$ it is $2^\kappa$. For example, an algebraic closure $\Omega$ of a finite prime field $\mathbb F_p$ is separable over $\mathbb F_p$ of countably infinite degree, so it has $2^{\aleph_0}$ embeddings over $\mathbb F_p$ into an algebraic closure of itself. Since $\Omega$ is algebraically closed, it is its own algebraic closure and each such embedding is an automorphism, so $\Omega$ has continuum many automorphisms over $\mathbb F_p$, in line with the uncountable automorphism group of Milne's Example 7.17.

## Statements

- [Counting embeddings by the separable degree](finite-and-infinite-separable-degree.md)
- [Passing to the relative separable subfield preserves the embedding count](passing-to-the-separable-subfield.md)
- [The embedding count of a separable extension of infinite degree](infinite-separable-rank.md)

## Related results

- [Number of embeddings into a separably closed field](../alg-hom-card-eq-finrank-of-is-sep-closed.md)
- [Every field has an algebraic closure](../../../algebraic-closures/algebraic-closure-existence.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Example 7.17, pp. 99–100, for the uncountable automorphism group of an algebraic closure of a finite prime field. This example is not a proof of the general embedding count.
