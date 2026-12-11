# Augmented actions for functional and pointwise constraints

Let $q:[a,b]\to\mathbb R^m$ be a path with fixed endpoints and $S[q]=\int_a^b L(q(t),\dot q(t),t)\,dt$. For finitely many scalar constraints $\Psi_j[q]=0$ on the path as a whole, the augmented functional with scalar multipliers $c_j$ is

$$S_c[q]=S[q]-\sum_{j=1}^s c_j\Psi_j[q].$$

For position constraints $F_j(q(t),t)=0$ at every time, the augmented action with multiplier functions $\lambda_j:[a,b]\to\mathbb R$ is instead

$$S_{\lambda}[q]=\int_a^b\left[L(q(t),\dot q(t),t)-\sum_{j=1}^s\lambda_j(t)F_j(q(t),t)\right]dt.$$

In the second expression each constraint term is evaluated before integration, with its own time-dependent weight.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Variational extremum](../is-variational-extremum.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§10.2.3–10.2.4, (10.2.12)–(10.2.14) and the augmented integral in Example 10.2.3, pp. 304–305. Remark 10.2.4 places the independence condition on the first variations of the finite list of functional constraints.

## Related topics

- [Lagrange multipliers](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/exists-eq-sum-smul-mfderiv-of-linear-ind.md): the general rule for finitely many independent scalar constraints gives scalar coefficients. It does not directly supply the time-dependent multipliers for a continuum of constraints.
