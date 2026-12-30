# Continuum population balances: coagulation with quadratic depletion

Let $c>0$ and $\delta>0$ be real constants and let $\nu$ be a Borel probability measure on the mass range
$[0,\infty)$. The mass velocity is $-\psi(x)$, where $\psi(x)=cx^2/2$ for $x\ge 0$. In the balance for the
probability law of mass at time $t\ge 0$, the coagulation rate $1/(t+\delta)$ is independent of both colliding masses and
multiplies the entire gain-minus-loss term. There is no nucleation or breakage.

There is exactly one family $(\mu_t)_{t\ge 0}$ of Borel probability measures on $[0,\infty)$ that is a weak solution
with $\mu_0=\nu$. Specifically, write $\langle\mu,f\rangle=\int f\,d\mu$ and let $\mu\star\mu$ denote the law of the sum
of two independent masses with law $\mu$. For every $f\in C^1(\mathbb R)$ with $f$ and $\psi f'$ bounded on
$[0,\infty)$ and every $t\ge 0$, both time integrands below are Lebesgue integrable on $[0,t]$ and

$$
\langle\mu_t,f\rangle=\langle\nu,f\rangle-\int_0^t\langle\mu_s,\psi f'\rangle\,ds
+\int_0^t\frac{\langle\mu_s\star\mu_s,f\rangle-\langle\mu_s,f\rangle}{s+\delta}\,ds.
$$

See the [solution for initial mass concentrated at zero](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-weak-solution-dirac-zero.md).
For comparison, see the [finite-bin balance](mass-conservation-in-a-finite-aggregation-breakage-model.md),
[fixed-pivot remapping](two-pivot-remapping.md) and [moment equations for size-independent growth](moment-equations-for-size-independent-growth.md).

## Depends on

- [Weak solution of the coagulation–transport equation](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-weak-solution.md)

## Proof depends on

## Sources

For existence and uniqueness:

- [A. Lambert and E. Schertzer, *Coagulation-transport equations and the nested coalescents*, Probability Theory and Related Fields 176 (2020), 77–147 (Definition 1.6 and Theorem 2.4(i), numbering of arXiv:1807.09153) (not read; unverified)][lambert2020coagulation].

For the fixed-pivot technique:

- S. Kumar and D. Ramkrishna, On the solution of population balance equations by discretization—I. A fixed pivot technique, *Chemical Engineering Science* 51 (1996) 1311–1332, Sections 3.2–3.4.

[lambert2020coagulation]: https://doi.org/10.1007/s00440-019-00914-4
