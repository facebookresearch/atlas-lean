# Number of supersingular j-invariants

In characteristic $2$ and $3$ there is one supersingular $j$-invariant. For a prime $p\ge5$ there are $\lfloor p/12\rfloor+\varepsilon_p$, where $\varepsilon_p$ is $0$, $1$, $1$, $2$ for $p\equiv1,5,7,11\pmod{12}$.

Let $p$ be a prime and $\bar{\mathbb{F}}_p$ an algebraic closure of $\mathbb{F}_p$. The number of isomorphism classes of [supersingular](is-supersingular.md) elliptic curves over $\bar{\mathbb{F}}_p$, equivalently of their $j$-invariants, is $1$ if $p=2$ or $p=3$, and for $p\ge 5$ it is

$$
\left\lfloor\frac{p}{12}\right\rfloor+\varepsilon_p,\qquad \varepsilon_p=\begin{cases}0&p\equiv1\pmod{12},\\1&p\equiv5,7\pmod{12},\\2&p\equiv11\pmod{12}.\end{cases}
$$

For example $p=5,7,11,13$ give $1,1,2,1$. In the notation of the supersingular $j$-invariant pages, this is the number of elements of the [set of supersingular $j$-invariants](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset.md) $\operatorname{ssJSet}(p)$, and for every prime $p$ it equals the [supersingular count formula](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-count-formula.md) at level $1$,

$$
\operatorname{ssCountFormula}(1,p)=\frac{p-1}{12}+\frac{2-\nu_2(p)}{4}+\frac{2-\nu_3(p)}{3},
$$

where $\nu_2(p)$ and $\nu_3(p)$ are the numbers of roots of $x^2+1$ and of $x^2+x+1$ in the field with $p$ elements.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Ss JSet](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset.md)
- [Ss Count Formula](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-count-formula.md)

## Proof depends on

- [The Legendre Hasse polynomial has simple roots](../hasse-invariant-and-the-legendre-curve/legendre-hasse-polynomial-simple-roots.md), for the number of supersingular Legendre parameters
- [Legendre parameters with a given j-invariant](../hasse-invariant-and-the-legendre-curve/legendre-parameters-with-a-given-j-invariant.md)
- [Supersingularity of the curves with j-invariant 0 and 1728](supersingularity-at-j-zero-and-1728.md)
- [Supersingular `j`-invariants in characteristic two](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset-two.md), for $p = 2$
- Over a separably closed field, elliptic Weierstrass models with equal j-invariant differ by a change of variables (Mathlib, `WeierstrassCurve.exists_variableChange_of_j_eq`)

## Expansion

This page is ready once its prerequisites on [Legendre parameters](../hasse-invariant-and-the-legendre-curve/legendre-parameters-with-a-given-j-invariant.md) and on the [curves with $j$-invariant $0$ and $1728$](supersingularity-at-j-zero-and-1728.md) are.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.11.12, item 1.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 47, item 2.
- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 30.1.5 and paragraph 42.3.8.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 4.
- Mathlib, [`WeierstrassCurve.exists_variableChange_of_j_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean#L329 "WeierstrassCurve.exists_variableChange_of_j_eq"), for the isomorphism of curves with the same $j$-invariant.

## Related topics

- [The Eichler–Deuring mass formula for supersingular elliptic curves](eichler-deuring-mass-formula-for-supersingular-curves.md): with the automorphism groups below and the supersingularity of the curves with $j = 0$ and $j = 1728$ it gives the same number for $p \ge 5$ by another route
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)
- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
