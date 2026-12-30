# The Eichler–Deuring mass formula for supersingular elliptic curves

For every prime $p$, adding up $1/\#\operatorname{Aut}(E)$ over the supersingular elliptic curves of characteristic $p$, one from each isomorphism class, gives $(p-1)/24$.

Let $p$ be a prime and $\bar{\mathbb{F}}_p$ an algebraic closure of $\mathbb{F}_p$. Then

$$
\sum_{[E]}\frac{1}{\#\operatorname{Aut}(E)}=\frac{p-1}{24},
$$

where $E$ runs over the [supersingular](is-supersingular.md) elliptic curves over $\bar{\mathbb{F}}_p$ taken up to isomorphism, and $\operatorname{Aut}(E)$ is the [automorphism group](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md) of $E$. Equivalently, $\sum_{[E]}2/\#\operatorname{Aut}(E)$ is the [Eichler mass](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/eichler-mass.md) of level $1$, $(p-1)\psi(1)/12=(p-1)/12$.

For example, for $p=2$ the only class has $j=0$ and $24$ automorphisms; for $p=3$ it has $12$, giving $1/12=2/24$; for $p=11$ the classes $j=1728$ and $j=0$ give $1/4+1/6=10/24$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)
- [Eichler Mass](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/eichler-mass.md)

## Proof depends on

- [The Legendre Hasse polynomial has simple roots](../hasse-invariant-and-the-legendre-curve/legendre-hasse-polynomial-simple-roots.md) for odd $p$, and [Supersingular `j`-invariants in characteristic two](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset-two.md) for $p=2$: there is a supersingular curve $E_0$ over $\bar{\mathbb{F}}_p$.
- [The Deuring correspondence for left ideal classes](deuring-correspondence-for-ideal-classes.md): with $\mathcal O_0=\operatorname{End}(E_0)$, the sum over the classes $[E]$ equals $\sum_{[I]}1/\#\mathcal O_R(I)^\times$ over the left ideal classes of $\mathcal O_0$.
- [Conjugation exchanges the left and right ideal classes of a quaternion order](conjugation-swaps-left-and-right-class-sets.md): $J=\bar I$ runs over the classes of right $\mathcal O_0$-ideals, with $\mathcal O_L(J)=\mathcal O_R(I)$.
- [The mass weight of a quaternionic right ideal](quaternion-ideal-mass-weight.md): $\#\mathcal O_L(J)^\times=2w_J$.
- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md): $\mathcal O_0$ is a maximal order of $B_{p,\infty}$, the definite quaternion algebra of discriminant $p$.
- [Eichler's mass formula for maximal orders over the rationals](eichler-mass-formula-for-maximal-orders.md): $\sum_{[J]}1/w_J=\varphi(p)/12=(p-1)/12$, so the sum over the classes $[E]$ is $(p-1)/24$.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 25.1.1, Corollary 42.3.7, paragraph 42.3.8 and equation (42.3.9), Example 42.3.11.
