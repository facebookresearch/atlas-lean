# Temperature and inward derivative forcing in heat flow

Consider a classical solution of the homogeneous heat equation on $x,t>0$ with $k>0$, in the sub-Gaussian growth class of the half-line data. For each $x>0$, $u(x,t)\to g(x)$ as $t\downarrow0$. The endpoint traces are continuous for $t>0$, and the derivative trace belongs to $L^1(0,T)$ for every finite $T>0$. For $x,t>0$, prescribing its continuous endpoint temperature $p$ gives

$$u_D(x,t)=\int_0^\infty G_D(x,y,t)g(y)\,dy+k\int_0^t \partial_yG_D(x,0,t-\tau)p(\tau)\,d\tau.$$

Prescribing instead its continuous increasing-coordinate derivative $q$ gives

$$u_N(x,t)=\int_0^\infty G_N(x,y,t)g(y)\,dy-k\int_0^t G_N(x,0,t-\tau)q(\tau)\,d\tau.$$

The prescribed quantities are alternatives: the second formula takes a derivative as input, not the temperature at the endpoint. The two traces in the common Green identity are regularity assumptions for that derivation, not two independently prescribed data.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md): symmetry transfers the homogeneous boundary conditions to the source variable.
- [Signed endpoint term in the heat representation](signed-endpoint-term-in-the-heat-representation.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.2, (3.2.11)–(3.2.15) and Remark 3.2.1(d), pp. 108–109.
