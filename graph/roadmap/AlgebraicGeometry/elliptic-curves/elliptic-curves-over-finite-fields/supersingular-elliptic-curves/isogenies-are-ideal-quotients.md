# Every isogeny from a supersingular curve is an ideal quotient

Up to an isomorphism of its target, every nonzero isogeny out of a supersingular curve over $\overline{\mathbb F}_p$ is the quotient map by the common kernel of a left ideal of the endomorphism ring.

Let $p$ be prime, let $k$ be an algebraic closure of $\mathbb F_p$, let $E$ be a [supersingular](is-supersingular.md) elliptic curve over $k$, and put $\mathcal O=\operatorname{End}_k(E)$. For a nonzero left ideal $I\subseteq\mathcal O$ let $\phi_I:E\to E_I=E/E[I]$ be the quotient isogeny by the [common kernel](supersingular-ideal-kernel.md) $E[I]$ of the elements of $I$. Then for every nonzero [isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $\phi:E\to E'$ of elliptic curves over $k$ there are a nonzero left ideal $I\subseteq\mathcal O$ and an isomorphism $\rho:E_I\to E'$ of elliptic curves with $\phi=\rho\circ\phi_I$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [The common kernel of a left endomorphism ideal](supersingular-ideal-kernel.md)
- [Isogeny of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)

## Proof depends on

- [An isogeny factors through a separable isogeny with contained kernel](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/factorization-through-a-separable-isogeny.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)

## Expansion

Voight's proof takes for $I$ the kernel ideal $I(H)=\{\alpha\in\mathcal O:\alpha(H)=0\}$ of the scheme-theoretic kernel $H$ of $\phi$. A good expansion adds a page for each of the following.

- For a finite subgroup scheme $H$ of $E$, the set $I(H)$ is a nonzero left ideal of $\mathcal O$, and if $H_1\subseteq H_2$ are two such subgroup schemes with $I(H_1)=I(H_2)$, then $H_1=H_2$.
- For every nonzero left ideal $I\subseteq\mathcal O$, the degree of $\phi_I$ is the reduced norm $\operatorname{nrd}(I)$, the greatest common divisor of the reduced norms of the elements of $I$, and $I(E[I])=I$.

With these, $H\subseteq E[I(H)]$ makes $\phi_{I(H)}$ factor through $\phi$; the two parts give $H=E[I(H)]$, so the two isogenies have the same degree and the factor is an isomorphism.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Corollary 42.2.21 (first statement) with its proof, pp. 776–777; 42.2.14, Lemma 42.2.15 and Proposition 42.2.16, pp. 775–776.
