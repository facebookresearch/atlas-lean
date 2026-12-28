# The Deuring correspondence for left ideal classes

Fix a supersingular curve $E_0$ over $\overline{\mathbb F}_p$. Taking quotients by common kernels matches the left ideal classes of $\operatorname{End}(E_0)$ with the isomorphism classes of supersingular curves, and the automorphism group of each curve with the units of the corresponding right order.

Let $p$ be prime, let $k$ be an algebraic closure of $\mathbb F_p$, and let $E_0$ be a [supersingular](is-supersingular.md) elliptic curve over $k$. Put $\mathcal O_0=\operatorname{End}_k(E_0)$ and $B_0=\mathcal O_0\otimes_{\mathbb Z}\mathbb Q$, and view $\mathcal O_0$ inside $B_0$. Call two nonzero left ideals $I,I'\subseteq\mathcal O_0$ [equivalent](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/norm-and-equivalence-of-left-ideals.md) when $I'=I\beta$ for some $\beta\in B_0^\times$. For a nonzero left ideal $I$ let $E_{0,I}=E_0/E_0[I]$ be the quotient of $E_0$ by the [common kernel](supersingular-ideal-kernel.md) of the elements of $I$, and let $\mathcal O_R(I)=\{b\in B_0:Ib\subseteq I\}$ be its [right order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md).

1. The assignment $I\mapsto E_{0,I}$ induces a bijection from the set of equivalence classes of nonzero left ideals of $\mathcal O_0$ onto the set of isomorphism classes of supersingular elliptic curves over $k$.
2. If $E$ is an elliptic curve over $k$ with $E\cong E_{0,I}$, then its [automorphism group](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md) satisfies $\operatorname{Aut}_k(E)\cong\mathcal O_R(I)^\times$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [The common kernel of a left endomorphism ideal](supersingular-ideal-kernel.md)
- [Isogeny of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)
- [Right Order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md)
- [Reduced norm and equivalence of left ideals of a maximal order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/norm-and-equivalence-of-left-ideals.md)
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)

## Proof depends on

- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md): $\mathcal O_0$ is a maximal order, so each nonzero left ideal $I\subseteq\mathcal O_0$ has left order $\mathcal O_0$.
- [Supersingularity is an isogeny invariant](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/supersingularity-is-an-isogeny-invariant.md): each quotient $E_{0,I}$ is supersingular.
- [Equivalent left ideals give isomorphic quotients of a supersingular curve](ideal-quotient-depends-only-on-the-class.md): the map in item 1 is well defined.
- [Any two supersingular elliptic curves over the algebraic closure are isogenous](supersingular-curves-are-isogenous.md) and [Every isogeny from a supersingular curve is an ideal quotient](isogenies-are-ideal-quotients.md): a nonzero isogeny $E_0\to E$ exhibits $E$ as some $E_{0,I}$, so the map is onto.
- [Pullback along an ideal quotient recovers the left ideal](ideal-quotient-pullback.md) and [Isomorphic lattices in a quaternion algebra lie in the same class](isomorphic-lattices-are-in-the-same-class.md): an isomorphism $E_{0,I}\to E_{0,I'}$ makes $I$ and $I'$ isomorphic left $\mathcal O_0$-modules, so $I'=I\beta$ and the map is one-to-one.
- [Automorphisms of an ideal quotient are right-order units](ideal-quotient-automorphism-group.md): item 2.

## Remarks

The source's claims beyond the statement above. A left ideal of $\mathcal O_0$ in the sense of a lattice $I\subset B_0$ with $\mathcal O_0I\subseteq I$ lies in $\mathcal O_0$ after multiplication by a suitable positive integer (proof of Theorem 42.3.2, p. 778), and over the maximal order $\mathcal O_0$ every such ideal is invertible (Voight, Proposition 16.1.2, p. 251). So the equivalence classes in item 1 are the elements of the left class set of $\mathcal O_0$, as defined on [Conjugation exchanges the left and right ideal classes of a quaternion order](conjugation-swaps-left-and-right-class-sets.md).

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 42.1.9, p. 770, and the opening paragraph of §42.2, p. 773, for the maximality of $\mathcal O_0$; Theorem 42.3.2 with its proof, pp. 778–779, and Corollary 42.3.7 with its proof, p. 779, which state the bijection onto the left class set of $\mathcal O_0$ and $\operatorname{Aut}(E)\cong\mathcal O_R(I)^\times$; Proposition 16.1.2, p. 251, and 42.2.1, p. 773, for the invertibility of the left ideals of the maximal order $\mathcal O_0$; proof of Corollary 42.2.28, p. 777, for writing every supersingular curve as an ideal quotient.
