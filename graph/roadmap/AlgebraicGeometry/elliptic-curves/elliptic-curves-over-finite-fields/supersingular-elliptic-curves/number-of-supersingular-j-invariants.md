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


- [The Eichler–Deuring mass formula for supersingular elliptic curves](eichler-deuring-mass-formula.md)
- [Automorphism groups of elliptic curves](../../isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)
- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
- [Finitely many supersingular `j`-invariants](ss-jset-finite.md)
- [Supersingularity of the family $y^2=x^3+b$](supersingular-j-zero-family.md)
- [Supersingularity of the family $y^2=x^3+ax$](supersingular-j-1728-family.md)
- [Supersingular `j`-invariants in characteristic two](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset-two.md)

## Expansion

In the Legendre route, for odd $p$ put $m=(p-1)/2$. The steps not represented here are to identify the supersingular parameters of $y^2=x(x-1)(x-\lambda)$, for $\lambda\ne 0,1$, with the roots of $H_p(\lambda)=\sum_{i=0}^m\binom mi^2\lambda^i$; prove that those roots are distinct; and count the fibers of $\lambda\mapsto j$, which have six elements away from $j=0,1728$. The exceptional fibers require a separate count, including the coincidence of the two exceptional values in characteristic $3$.

For the mass route, let $p\ge 5$, let $N$ be the finite number of supersingular $j$-invariants, and let $a$ and $b$ be the indicators that $1728$ and $0$, respectively, are supersingular. The automorphism orders are $2$ away from these values, $4$ at $1728$, and $6$ at $0$. Splitting the mass sum gives $(N-a-b)/2+a/4+b/6=(p-1)/24$, so $N=(p-1)/12+a/2+2b/3$. The [cubic family with constant term](supersingular-j-zero-family.md) gives $b=1$ when $p\equiv2\pmod 3$, and the [cubic family with linear term](supersingular-j-1728-family.md) gives $a=1$ when $p\equiv3\pmod 4$, by the short Weierstrass formula for $j$. The converses are still needed. With both equivalences, the four prime residue classes modulo $12$ give the stated floor formula.

For the quaternion route, use the right-ideal-class form of the Deuring correspondence and specialize Voight's Theorem 30.1.5 to discriminant $D=p$ and level $M=1$. The specialization to $(p-1)/12+\tfrac14(1-(\tfrac{-4}{p}))+\tfrac13(1-(\tfrac{-3}{p}))$ and the comparison with the level-one root-count formula are not represented by separate results here. For $p\ge5$, the comparison uses $2-\nu_2(p)=1-(\tfrac{-4}{p})$ and $2-\nu_3(p)=1-(\tfrac{-3}{p})$, where the symbols are Legendre symbols and the root counts are over $\mathbb F_p$.

The [characteristic-two result](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset-two.md) gives the geometric count at $p=2$; the geometric count at $p=3$ still needs a separate argument. Independently, the level-one expression evaluates to $1$ in both cases: the pairs of distinct-root counts $(\nu_2(p),\nu_3(p))$ are $(1,0)$ at $p=2$ and $(0,1)$ at $p=3$.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.11.12, item 1.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 47, item 2.
- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 30.1.5 and paragraph 42.3.8.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 4.
