# Lane–Emden solutions have a first zero below index 5

For $0 \le n < 5$ the Lane–Emden initial-value problem has a unique solution, which decreases strictly and reaches zero at a finite $\xi_1$ with negative slope; this is what gives polytropes of these indices a finite radius.

Let $n \ge 0$ be real. Consider the singular initial-value problem

$$
\theta'' + \frac{2}{\xi}\theta' + \theta^n = 0, \qquad \theta(0) = 1, \quad \theta'(0) = 0,
$$

understood through the equivalent integral equation $\theta(\xi) = 1 - \int_0^\xi s\,(1 - s/\xi)\,\theta(s)^n\,ds$ while $\theta > 0$.

**Theorem.**

1. For every $n \ge 0$ there is a unique solution on a maximal interval $[0, \xi_1)$ on which $\theta > 0$; it is strictly decreasing there, with $\theta(\xi) = 1 - \xi^2/6 + n\xi^4/120 + O(\xi^6)$.
2. If $0 \le n < 5$, then $\xi_1 < \infty$, $\theta(\xi) \to 0$ as $\xi \to \xi_1$, and $\omega_n := -\xi_1^2\theta'(\xi_1) > 0$.
3. If $n = 5$, $\xi_1 = \infty$ (the closed form $(1 + \xi^2/3)^{-1/2}$).

Part 2 is what defines the radius $R = \alpha\xi_1$ and the mass constant $\omega_n$ used in the [polytropic mass–radius relation](polytrope-mass-radius-relation.md); numerical values for $n = 1.5$ and $n = 3$ come from integrating the problem.

## Depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)

## Proof depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)

## Expansion

This node needs pages that state:

1. **Local existence and uniqueness at the singular point.** A contraction-mapping argument for the integral equation on $[0, \delta]$ (the kernel $s(1 - s/\xi)$ is bounded by $\xi$), giving a $C^2$ solution with the stated series, and continuation by standard ODE theory while $\theta > 0$.
2. **Monotonicity.** From $(\xi^2\theta')' = -\xi^2\theta^n < 0$, $\theta' < 0$ for $\xi > 0$.
3. **Finite zero for $n < 5$.** A Pohozaev-type identity, or the Emden–Fowler transformation $\theta = \xi^{-2/(n - 1)}w(\ln\xi)$ for $1 < n < 5$ with an energy argument, shows that a positive solution on $[0, \infty)$ is impossible; the cases $n \le 1$ follow by comparison with the closed forms for $n = 0$ and $n = 1$.
4. **Negative slope at the zero.** Uniqueness for the regular ODE at $\xi_1 > 0$ rules out $\theta'(\xi_1) = 0$.

A good expansion splits these into a local-existence page, a monotonicity lemma and the finite-zero theorem.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 4.1 (statement that solutions for $n < 5$ have a finite zero and those for $n \ge 5$ have infinite radius) and Table 4.1.
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of Chicago Press (1939), Chapter IV.
