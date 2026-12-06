# Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation

The Cole–Hopf solution of the 1D KPZ equation is defined as $h(t, x) = \log Z(t, x)$, where $Z > 0$ solves the multiplicative stochastic heat equation.

Because solutions of the 1D stochastic heat equation are only $(1/2 - \varepsilon)$-Hölder in space, the nonlinear gradient-squared term $(\partial_x h)^2$ in the formal 1D **Kardar–Parisi–Zhang (KPZ) equation**

$$
\partial_t h = \frac{1}{2}\partial_{xx} h + \frac{1}{2}(\partial_x h)^2 + \xi
$$

is classically ill-defined. Given initial data $h_0$ such that $Z_0 = e^{h_0}$ yields a strictly positive Walsh mild solution $Z(t, x) > 0$ of $\partial_t Z = \frac{1}{2}\partial_{xx} Z + Z\xi$ (or narrow-wedge initial data $Z_0 = \delta_0$), the **Cole–Hopf solution** of the KPZ equation is the continuous random field

$$
h(t, x) := \log Z(t, x), \qquad t > 0,\; x \in \mathbb{R}.
$$

By the Bertini–Giacomin theorem, under weak asymmetry $p - q = \sqrt{\varepsilon}$ and near-equilibrium initial data, the diffusively rescaled and centered WASEP height function converges in law to the Cole–Hopf solution.

## Depends on

- [Time derivative of the Cole–Hopf transform](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/classical-cole-hopf-residual-identity/classical-transform-has-deriv-at-t.md)
- [Wiener chaos expansion and Mueller strict positivity for the multiplicative SHE](mueller-strict-positivity-and-she-chaos-expansion.md)
- [Simple exclusion process (SSEP, ASEP, and TASEP)](../interacting-particle-systems/asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Time derivative of the Cole–Hopf transform](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/classical-cole-hopf-residual-identity/classical-transform-has-deriv-at-t.md)
- [Wiener chaos expansion and Mueller strict positivity for the multiplicative SHE](mueller-strict-positivity-and-she-chaos-expansion.md)

## Sources

- L. Bertini and G. Giacomin, *Stochastic Burgers and KPZ equations from particle systems*, Comm. Math. Phys. 183 (1997), 571–607, Theorem 2.3, [Springer](https://doi.org/10.1007/s002200050044).
- I. Corwin, *The Kardar–Parisi–Zhang equation and universality class*, Random Matrices Theory Appl. 1 (2012), 1130001, Section 2, [DOI](https://doi.org/10.1142/S2010326311300014).
