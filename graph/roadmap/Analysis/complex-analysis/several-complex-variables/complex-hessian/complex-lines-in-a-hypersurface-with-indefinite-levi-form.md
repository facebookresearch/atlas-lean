# Complex lines in a hypersurface with indefinite Levi form

Consider the real hypersurface in $\mathbb C^3$ given by

$$M=\{(z_1,z_2,w):\operatorname{Im}w=|z_1|^2-|z_2|^2\}.$$

Its Levi form on the complex tangent space is nondegenerate and indefinite. For every real $\theta$, the complex line $L_\theta=\{(e^{i\theta}s,s,0):s\in\mathbb C\}$ lies in $M$. Yet if a complex analytic subvariety of $\mathbb C^3$ contains all the $L_\theta$, it contains the whole plane $w=0$. Since that plane is not contained in $M$, no complex analytic subvariety contained in $M$ contains all these lines.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): use the side $r<0$, where $r=|z_1|^2-|z_2|^2-\operatorname{Im}w$; its differential is nonzero along $M$.
- [Complex Hessian](complex-hessian.md): the Levi form is the Hermitian form of the mixed complex second derivatives of $r$ restricted to the complex tangent space $r_{z_1}v_1+r_{z_2}v_2+r_wv_3=0$.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): a complex analytic subvariety is locally a common holomorphic zero set near every ambient point; the linked notion describes common zeros of germ representatives.

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): on each slice $z_2=s\ne0$, $w=0$, the identity theorem propagates vanishing of local defining functions from the circle $|z_1|=|s|$.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): ambient analytic subvarieties are relatively closed, which supplies the remaining slice $z_2=0$ in the plane.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.2, printed p. 197, and Figure 6.10, p. 198. Lebl states the containment of the entire plane without giving the slice proof. The PR description gives an independent verification. For the ambient analytic-set definition see [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182); for the Levi form restricted to complex tangent vectors see [Definition 2.3.5, p. 66](https://www.jirka.org/scv/scv.pdf#page=66).
- Pinned Mathlib gives the [one-variable identity theorem for accumulating zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L206-L214).
