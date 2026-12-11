# Interior equations with time-dependent position multipliers

For $a<b$, let $q:[a,b]\to\mathbb R^m$ be a smooth path subject to the smooth position constraints $F_j(q(t),t)=0$ for $1\le j\le s$. Use the augmented Lagrangian $L(q,v,t)-\sum_j\lambda_j(t)F_j(q,t)$, with $L$ smooth and the multiplier functions smooth. If $q$ is stationary for the augmented action under fixed-endpoint path variations with the multipliers held fixed, then for every interior $t$ and each $1\le k\le m$,

$$\partial_{q_k}L(q,\dot q,t)-\frac{d}{dt}\partial_{v_k}L(q,\dot q,t)-\sum_{j=1}^s\lambda_j(t)\,\partial_{q_k}F_j(q,t)=0.$$

The equations are coupled to $F_j(q(t),t)=0$. No derivative of a multiplier occurs: the constraints in the augmented integrand are independent of velocity.

## Depends on

- [Variational extremum](../is-variational-extremum.md): stationarity means that the derivative of the action vanishes along fixed-endpoint variations; test one real component of the vector path at a time.
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Augmented actions for functional and pointwise constraints](augmented-actions-for-functional-and-pointwise-constraints.md)

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): on the compact interval differentiate the smooth augmented integrand along a smooth variation in one path component. The multiplier times the position derivative of the constraint enters with a minus sign.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the velocity-variation term by parts. The endpoint term vanishes, and its coefficient is just the velocity derivative of the original Lagrangian.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): to pass from a zero integral against every interior variation to the component equation, test by a nonnegative smooth bump inside any interval where the continuous residual would have fixed nonzero sign (Lemma 10.1.1, p. 297).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=315), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.4, Example 10.2.3, (10.2.14)–(10.2.15), p. 305; §10.2.2, (10.2.8), p. 303, for independent component variations, and §10.1.2–10.1.3, pp. 296–298, for the first variation and interior Euler equation.
