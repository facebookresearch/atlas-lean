# Any two supersingular elliptic curves over the algebraic closure are isogenous

There is a nonzero isogeny between any two supersingular elliptic curves over an algebraic closure of $\mathbb F_p$.

Let $p$ be prime and let $k$ be an algebraic closure of $\mathbb F_p$. If $E$ and $E'$ are [supersingular](is-supersingular.md) elliptic curves over $k$, then there is a nonzero [isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $E\to E'$ defined over $k$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Isogeny of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)

## Proof depends on

- [A scalar power of supersingular Frobenius](scalar-power-of-supersingular-frobenius.md), for both curves over a common finite field of definition: over a large enough finite extension the Frobenius endomorphisms of $E$ and $E'$ are the same integer, so the two curves have the same number of points there.
- [The quadratic relation for Frobenius on an elliptic curve](frobenius-quadratic-relation.md), which determines the Frobenius trace, and so the number of points, once the Frobenius endomorphism is an integer.
- [Tate's isogeny theorem for elliptic curves over finite fields](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/tate-isogeny-theorem.md), which turns equal point counts into an isogeny.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Lemma 42.1.11 with its proof, p. 772. The lemma states that $\operatorname{Hom}(E,E')$ has rank $4$, so it is nonzero. In the first two paragraphs of its proof, the Frobenius endomorphism of each curve over a large enough finite field is shown to be an integer, the two curves then have equally many points over that field, and $E$ and $E'$ are concluded to be isogenous.
