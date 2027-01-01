# Integral identities for a strongly continuous semigroup and its generator

Let $(T(t))_{t\ge0}$ be a [strongly continuous contraction semigroup](strongly-continuous-contraction-semigroups.md) on a real Banach space $L$ with generator $A$. Integrals below are Riemann integrals of continuous $L$-valued functions. Then:

1. for every $f\in L$ and $t\ge0$, $\int_0^tT(s)f\,ds\in\mathcal D(A)$ and $A\int_0^tT(s)f\,ds=T(t)f-f$;
2. for every $f\in\mathcal D(A)$ and $t\ge0$, $T(t)f\in\mathcal D(A)$, $\frac{d}{dt}T(t)f=AT(t)f=T(t)Af$, and

$$T(t)f-f=\int_0^tT(s)Af\,ds .$$

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)

## Expansion

- Agreement of Riemann and Lebesgue–Bochner integrals for continuous Banach-space-valued functions on compact intervals.
- The generator difference quotient of the integrated orbit in item 1 and the limits of its two endpoint averages.
- Invariance of $\mathcal D(A)$ and differentiability of the orbit in item 2, with a right derivative at zero.
- The integral formula for $f\in\mathcal D(A)$.

## Proof depends on

- [Continuous linear maps commute with interval integrals](../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md), for the action of $T(h)$ on the integral in item 1 when $h>0$.
- [Subtracting interval integrals at four endpoints](../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/subtracting-interval-integrals-at-four-endpoints.md), for the difference between the integrals over $[h,t+h]$ and $[0,t]$ in item 1, with $(a,b,c,d)=(h,t+h,0,t)$.
- [Derivative of an interval integral at the upper endpoint](../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the endpoint averages at $0$ and $t$ of the orbit extended by the constant value $f$ at negative times.
- [Integral of a derivative on an ordered interval](../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the integral formula in item 2.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 1, Section 1.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, 1983, Chapter 1.
