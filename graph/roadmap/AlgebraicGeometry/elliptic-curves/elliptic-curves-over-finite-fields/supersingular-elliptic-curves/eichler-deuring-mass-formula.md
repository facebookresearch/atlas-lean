# The Eichler–Deuring mass formula for supersingular elliptic curves

Summing $1/\#\operatorname{Aut}(E)$ over the isomorphism classes of supersingular elliptic curves in characteristic $p$ gives $(p-1)/24$, for every prime $p$.

Let $p$ be a prime and $\bar{\mathbb{F}}_p$ an algebraic closure of $\mathbb{F}_p$. Then

$$
\sum_{[E]}\frac{1}{\#\operatorname{Aut}(E)}=\frac{p-1}{24},
$$

the sum running over the isomorphism classes of [supersingular](is-supersingular.md) elliptic curves $E$ over $\bar{\mathbb{F}}_p$, and $\operatorname{Aut}(E)$ the [automorphism group](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md) of $E$. Equivalently, $\sum_{[E]}2/\#\operatorname{Aut}(E)$ is the [Eichler mass](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/eichler-mass.md) of level $1$, $(p-1)\psi(1)/12=(p-1)/12$.

For example, for $p=2$ the only class has $j=0$ and $24$ automorphisms; for $p=3$ it has $12$, giving $1/12=2/24$; for $p=11$ the classes $j=1728$ and $j=0$ give $1/4+1/6=10/24$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)
- [Eichler Mass](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/eichler-mass.md)

## Proof depends on


- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
- [The mass weight of a quaternionic right ideal](quaternion-ideal-mass-weight.md)
- [Automorphisms of an ideal quotient are right-order units](ideal-quotient-automorphism-group.md)

## Expansion

On the quaternionic side, the required theorem is the Eichler mass formula over $\mathbb Q$ for maximal orders in definite quaternion algebras. For discriminant $p$ it gives $\sum_{[J]}1/w_J=(p-1)/12$ over right ideal classes. The ideal-mass weight is defined separately; the theorem and the quaternion-order zeta-function computation that evaluates this sum remain to be supplied.

On the elliptic-curve side, the ideal-quotient lemmas identify the automorphisms of $E/E[I]$ with the units of the right order of a left ideal $I$. The class-set argument still needs the precise ideal-class form of the Deuring correspondence and the passage from left ideal classes with right orders to right ideal classes with left orders. The underlying prerequisites include maximality and discriminant $p$ for the endomorphism order of a supersingular curve, and independence of the quotient curve’s isomorphism class from the integral representative of the left ideal class. In the right-ideal convention, the resulting identity $\#\operatorname{Aut}(E)=\#\mathcal O_L(J)^\times=2w_J$ converts the quaternionic mass to $(p-1)/24$.

The existing Eichler mass page supplies the level-one mass expression. To express it as a sum over supersingular $j$-invariants, identify their normalized automorphism weights with $\#\operatorname{Aut}(E)/2$ for the corresponding geometric isomorphism classes.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 25.1.1, Corollary 42.3.7, paragraph 42.3.8 and equation (42.3.9), Example 42.3.11.
