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


## Depends on

- [Time derivative of the Cole–Hopf transform](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/classical-cole-hopf-residual-identity/classical-transform-has-deriv-at-t.md)
- [Mild solutions of the multiplicative SHE with measure initial data and the chaos series from a point](she-with-measure-initial-data-and-chaos-series.md)
- [Mueller's strict positivity theorem for the multiplicative SHE](mueller-strict-positivity.md)

## Proof depends on

- [Time derivative of the Cole–Hopf transform](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/classical-cole-hopf-residual-identity/classical-transform-has-deriv-at-t.md)
- [Mild solutions of the multiplicative SHE with measure initial data and the chaos series from a point](she-with-measure-initial-data-and-chaos-series.md)
- [Mueller's strict positivity theorem for the multiplicative SHE](mueller-strict-positivity.md)

## Sources

- I. Corwin, *The Kardar–Parisi–Zhang equation and universality class*, Random Matrices Theory Appl. 1 (2012), 1130001, Section 2, [DOI](https://doi.org/10.1142/S2010326311300014).
