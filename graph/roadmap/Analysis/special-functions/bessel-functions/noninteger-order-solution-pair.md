# Independent Bessel solutions of opposite noninteger orders

Let $p\in\mathbb R\setminus\mathbb Z$. The two real functions $x\mapsto J_p(x)$ and $x\mapsto J_{-p}(x)$ are linearly independent solutions of Bessel’s equation of order $p$ on $x>0$. Here $J_q$ denotes the Bessel function of the first kind of order $q$.

## Depends on

- [Bessel’s differential equation](bessel-differential-equation.md)
- [Bessel function of the first kind](bessel-j.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence of the two functions over $\mathbb R$.

## Proof depends on

- [Shifting the Gamma function by a natural number](../gamma-function/gamma-add-nat-eq.md): the products in the two series are expressed using the shifts of $\Gamma(1+p)$ and $\Gamma(1-p)$.
- [The complex gamma function has no zeros away from its poles](../gamma-function/gamma-function-no-zeros.md): for noninteger $p$ the two gamma normalizations are nonzero.

## Expansion

Attach the construction and independence on $x>0$ of the two Frobenius solutions, $x^p$ and $x^{-p}$ times series in $x^2$ with constant term one, used in Lebl, §7.3.3, p. 347, before their normalization on p. 348.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.3.3, p. 347 (two independent solutions for noninteger order) and p. 348 (normalization and independence of $J_p$ and $J_{-p}$).
