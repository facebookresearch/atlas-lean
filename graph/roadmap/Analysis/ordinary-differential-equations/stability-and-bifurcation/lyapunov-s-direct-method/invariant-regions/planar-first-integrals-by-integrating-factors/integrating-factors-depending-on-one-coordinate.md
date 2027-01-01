# Integrating factors depending on one coordinate

Let $M,N$ be continuously differentiable real functions on an open region $D$ in the plane. For the equation $M\,dx+N\,dy=0$, either of the following tests gives an integrating factor locally on $D$:

- If $N$ never vanishes on $D$ and $(M_y-N_x)/N=P(x)$ there, take $u(x,y)=\exp A(x)$, where $A'=P$ on the interval of $x$-coordinates.
- If $M$ never vanishes on $D$ and $(N_x-M_y)/M=Q(y)$ there, take $u(x,y)=\exp B(y)$, where $B'=Q$ on the interval of $y$-coordinates.

In each case the multiplied equation has a potential near each point of $D$. If $D$ is simply connected, it has a potential on $D$.

## Depends on

- [Integrating factor for a planar differential equation](planar-integrating-factor.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): $A'=P$ and $B'=Q$ are ordinary derivatives.
- [Simply connected space](../../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential used to form the multiplier.

## Proof depends on

- [Differential equation for a planar integrating factor](equation-for-a-planar-integrating-factor.md): setting one partial derivative of $u$ to zero gives a scalar linear equation.
- [Integrating factor for a linear equation](../../../../../../Biology/epidemiology/sir-seir-and-sis-models/global-behaviour-of-the-sir-model/eq-mul-exp-integral-of-has-deriv-at.md): the single-coordinate factor solves $u'=Pu$ or $u'=Qu$.
- [Local exactness of closed `1`-forms](../../../../../real-functions/multivariable-calculus/integration-in-several-variables/poincar-lemma-for-differential-forms/exists-mem-nhds-forall-has-fderiv-at-of.md): equality of the crossed partials supplies a local potential.
- [Equal crossed partials give a potential on a simply connected planar region](crossed-partials-give-a-potential-on-simply-connected-regions.md): the potential on all of $D$ when $D$ is simply connected.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), read under its CC BY-SA 4.0 licence: §1.8.2, pp. 68–69, the tests immediately before Example 1.8.6; §1.8.1, Theorem 1.8.1, p. 65, and the paragraph after Example 1.8.4, p. 67 (local and regional potential criteria; the source asks for a region with no holes, made precise here as simple connectivity).
