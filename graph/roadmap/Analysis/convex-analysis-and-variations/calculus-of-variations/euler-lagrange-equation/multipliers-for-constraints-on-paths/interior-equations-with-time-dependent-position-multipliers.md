# Interior equations with time-dependent position multipliers

For $a<b$, let $q:[a,b]\to\mathbb R^m$ be a smooth path subject to the smooth position constraints $F_j(q(t),t)=0$ for $1\le j\le s$. Use the augmented Lagrangian $L(q,v,t)-\sum_j\lambda_j(t)F_j(q,t)$, with $L$ smooth and the multiplier functions smooth. Suppose that for every smooth $h:[a,b]\to\mathbb R^m$ with $h(a)=h(b)=0$, the derivative of $S_\lambda[q+\varepsilon h]$ at $\varepsilon=0$ is zero, with the functions $\lambda_j$ fixed. Only $q$ must satisfy the position constraints; the trial paths $q+\varepsilon h$ need not. Then for every interior $t$ and each $1\le k\le m$,

$$\partial_{q_k}L(q,\dot q,t)-\frac{d}{dt}\partial_{v_k}L(q,\dot q,t)-\sum_{j=1}^s\lambda_j(t)\,\partial_{q_k}F_j(q,t)=0.$$

The equations are coupled to $F_j(q(t),t)=0$. No derivative of a multiplier occurs: the constraints in the augmented integrand are independent of velocity.

## Depends on

- [Variational extremum](../is-variational-extremum.md): the linked scalar definition tests smooth perturbations supported inside the interval. Here the ambient fixed-endpoint hypothesis allows in particular $h(t)=\varphi(t)e_k$ with such a scalar test $\varphi$.
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Augmented actions for functional and pointwise constraints](augmented-actions-for-functional-and-pointwise-constraints.md)

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): on the compact interval differentiate the smooth augmented integrand along a smooth variation in one path component. The multiplier times the position derivative of the constraint enters with a minus sign.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): apply the product rule to $P_k\varphi$, where $P_k=\partial_{v_k}L(q,\dot q,t)$. Integrating the derivative gives zero because $\varphi$ vanishes at the endpoints. The constraint term contributes nothing to $P_k$.
- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): if the continuous residual is nonzero at an interior time, choose a closed interval about that time on which it has strict constant sign. Translate and rescale the one-dimensional nonnegative kernel to have support there and integral one. Testing that component gives a nonzero integral, a contradiction.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=315), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.4, Example 10.2.3, (10.2.14)–(10.2.15), p. 305; §10.2.2, (10.2.8), p. 303, for independent component variations, and §10.1.2–10.1.3, pp. 296–298, for the first variation and interior Euler equation. Example 10.2.3 gives the augmented action and the resulting equation. The componentwise first variation and interior sign test use (10.2.8) and Lemma 10.1.1 respectively; the particular choice of test kernel is not part of the example.
