# One period of interval Schrödinger intensity determines the initial state up to phase

Let $L,\kappa>0$ and $f\in L^2(0,L;\mathbb C)$. Put $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $c_n=\int_0^L f(x)e_n(x)\,dx$, $\omega=\kappa\pi^2/L^2$, and $T=2\pi/\omega$. The Dirichlet evolution of $f$ for $u_t=i\kappa u_{xx}$ is $u(t)=\sum_{n\ge1}c_ne^{-i\omega n^2t}e_n$, the series converging in $L^2((0,T)\times(0,L))$. The intensity $\rho(t,x)=|u(t,x)|^2$, known almost everywhere on $(0,T)\times(0,L)$, determines $f$ up to a constant complex scalar of modulus one. Explicitly, for integers $d\ge0$, $k\ge1$, measure

$$
 A(d,k)=\frac{2}{T}\int_0^T\int_0^L \rho(t,x)e^{i\omega dt}\cos(k\pi x/L)\,dx\,dt.
$$

Then for $m>n\ge1$ and $j\ge1$,

$$
 c_m\overline{c_n}=A(m^2-n^2,m-n),\qquad |c_j|^2=-A(0,2j).
$$

In contrast, the time-averaged spatial density $\bar\rho(x)=\frac1T\int_0^T\rho(t,x)\,dt$ alone determines exactly the populations $|c_j|^2$: arbitrary independent changes of the phases of the coefficients preserve that average.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Orthonormality of the sine basis on the unit interval](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=223), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.5)–(6.2.9), printed pp. 213–214, for the forward modal time factors, eigenfunction expansion and initial coefficients. The main result is derived here.
