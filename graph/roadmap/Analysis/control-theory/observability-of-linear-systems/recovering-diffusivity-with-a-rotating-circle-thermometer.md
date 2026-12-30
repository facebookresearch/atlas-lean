# Recovering diffusivity with a rotating circle thermometer

Consider heat flow $u_t=\kappa u_{xx}$ on the circle of circumference $2\pi$. Both the diffusivity $\kappa>0$ and the initial temperature $f\in L^2(dx/(2\pi))$ are unknown. Write $a_n=\frac1{2\pi}\int_0^{2\pi}f(x)e^{-inx}\,dx$ for the Fourier coefficients of $f$; the temperature at time $t>0$ is $u(t,x)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inx}$. The time step $h>0$, initial sensor angle $x_0$ and rotation step $\theta$ are known. Observe the entire exact sequence of scalar samples

$$
 y_j=u(jh,x_0+j\theta),\qquad j=1,2,\ldots.
$$

If $\theta/(2\pi)$ is irrational, **every nonconstant record determines both $\kappa$ and $f$**, with $f$ determined up to almost-everywhere equality. A constant record determines the matching constant initial temperature but gives no information about $\kappa$. The result works for complex data and in particular for real initial temperatures and real measurements.

If $\theta/(2\pi)=p/q$ in lowest terms ($q\ge1$), joint identification fails even among real single-frequency profiles producing nonconstant records. At fixed known diffusivity the precise information in the record is as follows. Write $A_n=e^{inx_0}a_n$. The mean $a_0$ is always visible. For each $n>0$ with $q\nmid 2n$, both $A_n$ and $A_{-n}$ are visible separately. When $q\mid 2n$, only $A_n+A_{-n}$ is visible. These are the only losses at fixed diffusivity. Even in the irrational case with diffusivity known, inversion from the sample supremum norm to the initial $L^2$ norm is not continuous at the zero record.

## Depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Observability of discrete-time linear systems over a finite horizon](observability-rank-condition-discrete-time.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22) and Remark 4.5.1(b), printed p. 162, for complex Fourier modes, orthogonality, Parseval and the periodic two-dimensional eigenspaces; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the decay factor of a separated heat mode. The main result is derived here.
