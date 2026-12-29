# Equal crossed partials give a potential on a simply connected planar region

On a planar region without holes, an equation $M\,dx+N\,dy=0$ whose coefficients are continuously differentiable and have equal crossed partial derivatives has a potential on the whole region.

Let $D$ be a [simply connected](../../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md) open region in the plane, and let $M,N$ be [continuously differentiable](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) real functions on $D$ with $M_y=N_x$ throughout $D$. Then the equation $M\,dx+N\,dy=0$ is [exact on $D$](exact-first-order-equation-in-the-plane.md): some differentiable function $F:D\to\mathbb R$ has $F_x=M$ and $F_y=N$ throughout $D$.

## Depends on

- [Exact first-order equation in the plane](exact-first-order-equation-in-the-plane.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Simply connected space](../../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)

## Proof depends on

- [Local exactness of closed `1`-forms](../../../../../real-functions/multivariable-calculus/integration-in-several-variables/poincar-lemma-for-differential-forms/exists-mem-nhds-forall-has-fderiv-at-of.md): potentials near each point.

The remaining inputs are listed under Expansion.

## Expansion

The source states this criterion without proof. A good expansion adds a page showing that on a simply connected open set the local potentials of a closed $1$-form fit together into one potential, for instance a page on the invariance of line integrals of closed $1$-forms under homotopies of paths with fixed endpoints.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), read under its CC BY-SA 4.0 licence: §1.8.1, the paragraph after Example 1.8.4, p. 67, where the region is required to have no holes, made precise here as simple connectivity; Theorem 1.8.1, p. 65, for the local version.
