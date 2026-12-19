# A linear remainder that is not a Weierstrass polynomial

In holomorphic germs at $(0,0)\in\mathbb C^2$, divide the function

$$f(z,w)=e^z+z^4e^w+zw^2e^w+zw$$

by $P(z,w)=w^2+z^3$, using $w$ as the polynomial variable. The Weierstrass quotient is $q(z,w)=ze^w$, and the remainder is $r(z,w)=zw+e^z$. Thus the remainder has degree one in $w$ over the ring of holomorphic germs in $z$, as required by the degree bound. It is not a Weierstrass polynomial: its leading coefficient is $z$, not $1$, and its constant coefficient takes the value $1$ at $z=0$.

## Depends on

- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): the coefficients of polynomials in $w$ are germs in the parameter $z$ at zero.
- [Is Weierstrass Polynomial](../weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the divisor is monic in $w$, and its lower coefficients vanish at the parameter origin.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the displayed quotient and the coefficients of the remainder are holomorphic.
- [Weierstrass division theorem, uniqueness](weierstrass-division-unique.md): multiplying $ze^w$ by $w^2+z^3$ recovers exactly the two terms containing $e^w$. The remaining two terms form a polynomial in $w$ of degree less than two, so uniqueness identifies this quotient and remainder.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=176), v4.5 (December 9, 2026), §6.2, worked example immediately following the proof of Theorem 6.2.5, printed p. 176. The division statement and its degree bound are on [p. 175](https://www.jirka.org/scv/scv.pdf#page=175); the Weierstrass polynomial convention is Definition 6.2.2, p. 169.
