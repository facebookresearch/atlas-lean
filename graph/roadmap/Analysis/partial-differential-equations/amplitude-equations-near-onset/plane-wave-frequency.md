# Plane-wave frequency for complex Ginzburg–Landau dynamics

Take $\varepsilon>0$ and $c_1,c_3,k\in\mathbb R$ with $k^2<\varepsilon$.
Use $i^2=-1$ and the following sign convention for the complex amplitude $A$:

$$
\partial_t A=\varepsilon A+(1+ic_1)\partial_x^2 A-(1-ic_3)|A|^2 A.
$$

The plane wave

$$
A_k(x,t)=\sqrt{\varepsilon-k^2}\,e^{i(kx-\Omega_k t)},
\qquad \Omega_k=-c_3\varepsilon+(c_1+c_3)k^2,
$$

solves this equation pointwise for every position $x\in\mathbb R$ and
time $t\in\mathbb R$. At $k=0$ the solution is spatially uniform with
frequency $-c_3\varepsilon$.

## Depends on

- [Coordinate derivatives of real and imaginary parts](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Derivative of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Modulus of an exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Exponential at zero](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)

## Sources

- M. C. Cross and P. C. Hohenberg, [*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09), *Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.c, p. 880, (4.49)–(4.53b), specialised to one space dimension.
