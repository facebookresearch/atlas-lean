# Automorphisms of an ideal quotient are right-order units

Let $p$ be prime, let $k$ be an algebraic closure of $\mathbb F_p$, and let $E$ be a supersingular elliptic curve over $k$. Put $\mathcal O=\operatorname{End}_k(E)$ and $B=\mathcal O\otimes_{\mathbb Z}\mathbb Q$, the rational endomorphism algebra. For a nonzero left ideal $I\subseteq\mathcal O$, set $E_I=E/E[I]$, the elliptic-curve quotient by the common kernel subgroup scheme. View $I$ inside $B$ via $\mathcal O\subseteq B$ and define its right order by $\mathcal O_R(I)=\{b\in B:Ib\subseteq I\}$. Then the group of elliptic-curve automorphisms of $E_I$ over $k$ satisfies

$$
\operatorname{Aut}_k(E_I)\cong\mathcal O_R(I)^\times,
$$

where the group on the right consists of the invertible elements of the right order.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [The common kernel of a left endomorphism ideal](supersingular-ideal-kernel.md)
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)

## Proof depends on

- [Pullback along an ideal quotient recovers the left ideal](ideal-quotient-pullback.md)
- [Is Maximal Order](../../../../Algebra/not-yet-classified/order/is-maximal-order.md)

## Sources

- John Voight, Quaternion Algebras, Graduate Texts in Mathematics 288, Springer (2021), doi:10.1007/978-3-030-56694-4, corrected edition v.1.0.7u, Lemma 42.2.10 and equation (42.2.11), p. 775; Corollary 42.3.7, p. 779.
