# Pullback along an ideal quotient recovers the left ideal

Let $p$ be prime, let $k$ be an algebraic closure of $\mathbb F_p$, and let $E$ be a supersingular elliptic curve over $k$. Put $\mathcal O=\operatorname{End}_k(E)$ and take a nonzero left ideal $I\subseteq\mathcal O$. Let $E_I=E/E[I]$ be the elliptic curve obtained by quotienting by the common kernel subgroup scheme, and let $\phi_I:E\to E_I$ be the quotient isogeny. Give the additive group $\operatorname{Hom}_k(E_I,E)$ of elliptic-curve homomorphisms the left $\mathcal O$-action by postcomposition, and give $I$ the action by left multiplication. Then precomposition by $\phi_I$ gives an isomorphism of left $\mathcal O$-modules

$$
\operatorname{Hom}_k(E_I,E)\longrightarrow I,\qquad f\longmapsto f\circ\phi_I.
$$

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [The common kernel of a left endomorphism ideal](supersingular-ideal-kernel.md)

## Proof depends on

- [Is Maximal Order](../../../../Algebra/not-yet-classified/order/is-maximal-order.md)

## Sources

- John Voight, Quaternion Algebras, Graduate Texts in Mathematics 288, Springer (2021), doi:10.1007/978-3-030-56694-4, corrected edition v.1.0.7u, Lemma 42.2.8 and equation (42.2.9), p. 774.
