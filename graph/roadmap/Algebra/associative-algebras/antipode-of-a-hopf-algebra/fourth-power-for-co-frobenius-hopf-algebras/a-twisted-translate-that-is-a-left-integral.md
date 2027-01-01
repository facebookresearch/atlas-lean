# A twisted translate that is a left integral

Let $H$ be a Hopf algebra over a field $k$, with coproduct
$\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and bijective antipode
$S$. Put $T=S^{-1}$. Let $\lambda:H\to k$ be a linear functional satisfying
$\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h\in H$. For each $h\in H$ define
$\nu_h(x)=\sum\lambda(T^3(h_1)x h_2)$, where $T^3$ denotes three applications
of $T$. Then $\nu_h$ is again a left integral, that is,

$$
\sum x_1\nu_h(x_2)=\nu_h(x)1\qquad(x\in H).
$$

This permits $\nu_h=0$.

## Depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)

## Proof depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md): use coassociativity and the antipode identity on the middle factors.
- [Translating a left integral on both sides](translating-a-left-integral-on-both-sides.md): use the ordered factors $T^3(h_1)$ and $h_2$.
- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md): three inverse antipodes reverse the coproduct.
- [The antipode reverses products](../unipotence-from-commuting-degree-one-elements/antipode-reverses-products.md): the even iterate $T^2$ preserves products.
- [The antipode fixes the unit](../unipotence-from-commuting-degree-one-elements/antipode-fixes-unit.md): the even iterate fixes $1$.

## Expansion

Contract the two middle tensor factors of the iterated coproduct and compare
the inverse powers in this convention with the calculation in Lemma 2.5.

## Sources

For the application: M. Beattie, D. Bulacu and B. Torrecillas, *Radford’s
$S^4$ formula for co-Frobenius Hopf algebras*, arXiv:math/0511535v2,
§1.1, pp. 2–3, and Lemma 2.5, p. 5.
