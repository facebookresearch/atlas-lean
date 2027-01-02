# Equivalent left ideals give isomorphic quotients of a supersingular curve

Replacing a left ideal of the endomorphism ring by another ideal in its left class does not change the isomorphism class of the quotient curve.

Let $p$ be prime, let $k$ be an algebraic closure of $\mathbb F_p$, and let $E$ be a [supersingular](is-supersingular.md) elliptic curve over $k$. Put $\mathcal O=\operatorname{End}_k(E)$ and $B=\mathcal O\otimes_{\mathbb Z}\mathbb Q$, and view $\mathcal O$ inside $B$. For a nonzero left ideal $I\subseteq\mathcal O$ let $E_I=E/E[I]$ be the quotient of $E$ by the [common kernel](supersingular-ideal-kernel.md) $E[I]$ of the elements of $I$, a subgroup scheme of $E$. If $I$ and $J$ are nonzero left ideals of $\mathcal O$ and $J=I\beta$ for some $\beta\in B^\times$, then $E_I$ and $E_J$ are isomorphic elliptic curves over $k$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [The common kernel of a left endomorphism ideal](supersingular-ideal-kernel.md)
- [Isogeny of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)

## Proof depends on

- [An isogeny factors through a separable isogeny with contained kernel](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/factorization-through-a-separable-isogeny.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Lemma 42.2.7 with its proof, p. 774, using 42.2.1–42.2.6, pp. 773–774.
