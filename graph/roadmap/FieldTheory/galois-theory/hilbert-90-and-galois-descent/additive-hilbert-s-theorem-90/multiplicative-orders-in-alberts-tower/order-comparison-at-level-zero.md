# The first step of Albert’s tower preserves multiplicative order

Let $p$ be a prime, $K$ a field of characteristic $p$ and $c_0\in K$ a solution of $c_0^p-c_0=1$. Set $a_0=c_0^{p-1}$ and $N_0=1+p+\cdots+p^{p-1}$. This is the initial step of Albert’s recursion, with $c_{-1}=a_{-1}=1$.

Then $c_0$ and $a_0$ are nonzero, and

$$
c_0^{N_0}=1,\qquad \gcd(\operatorname{ord}(c_0),p-1)=1,\qquad
\operatorname{ord}(a_0)=\operatorname{ord}(c_0).
$$

Here the orders are the least positive exponents giving $1$ in $K^\times$. The statement includes $p=2$, when $a_0=c_0$.

## Depends on

- [The Artin–Schreier map](../artin-schreier-map.md), with parameter $1$.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), applied in the multiplicative group of the field.

## Proof depends on

- [The Frobenius power endomorphism](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md) in characteristic $p$.
- [The roots of $X^p-X$ are the prime subfield](../roots-of-x-p-minus-x.md), for the product over the $p$ translates.
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md).
- [A coprime power preserves the order of a monoid element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-a-coprime-power.md), with exponent $p-1$.

## Expansion

State the annihilating exponent and the coprimality result separately from the equality of orders, for every prime including $2$.

## Sources

- Leandro Cagliero, Allen Herman and Fernando Szechtman, [*Artin-Schreier towers of finite fields*](https://arxiv.org/abs/2405.10159v3), arXiv:2405.10159v3, p. 1, recursion and (1.1)–(1.2) (not read; unverified).
- The notation comes from the tower recursion. The product identity, coprimality and order comparison for an arbitrary field containing this root are derived here.
