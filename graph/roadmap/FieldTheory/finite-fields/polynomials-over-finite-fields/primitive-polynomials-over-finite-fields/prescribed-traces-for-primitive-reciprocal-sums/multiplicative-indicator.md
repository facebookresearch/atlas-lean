# Detecting power freeness by multiplicative characters

Put $K=\mathbb F_{q^n}$ with $q$ a prime power and $n\ge1$. For a positive divisor $e$ of $q^n-1$, put $\theta(e)=\varphi(e)/e$. For $y\in K^\times$, define

$$P(d,y)=\frac{\mu(d)}{\varphi(d)}\sum_{\operatorname{ord}(\psi)=d}\psi(y),\qquad P_e(y)=\theta(e)\sum_{d\mid e}P(d,y).$$

The inner sum ranges over multiplicative characters of $K^\times$ of **exact** order $d$. Then $P_e(y)$ equals $1$ when $y$ is $e$-free and $0$ otherwise. Extend every multiplicative character of $K^\times$, the trivial one included, to $K$ by $\psi(0)=0$; then $P(d,0)=0$ for every $d$, so $P_e(0)=0$, and $0$ is not $e$-free.

## Depends on

- [Power freeness in the multiplicative group of a finite field](power-freeness.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Characters of simple representations of a finite abelian group are homomorphisms](../../../../../RepresentationTheory/finite-group-representations/representations-of-finite-abelian-groups/abelian-simple-char-is-hom.md), for one-dimensional characters as multiplicative homomorphisms.

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Sum primitive Roots eq moebius](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/gcd-sums-and-unitary-divisors/ramanujan-sums/identities-for-ramanujan-sums/sum-primitive-roots-eq-moebius.md), for the Möbius weight from primitive complex roots of unity.

## Expansion

The remaining step is the character indicator on the cyclic group: group the characters by exact order and apply Möbius inversion over divisors of $e$. Keep the factor $\varphi(e)/e$ outside the divisor sum.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §2, pp. 2–3, definitions of $P(d,\xi)$, $P_e(\xi)$ and their indicator interpretation. Published in *Finite Fields and Their Applications* 84 (2022), 102094.
