# Complex lines in a hypersurface with indefinite Levi form

Consider the real hypersurface in $\mathbb C^3$ given by

$$M=\{(z_1,z_2,w):\operatorname{Im}w=|z_1|^2-|z_2|^2\}.$$

Its Levi form on the complex tangent space is nondegenerate and indefinite. For every real $\theta$, the complex line $L_\theta=\{(e^{i\theta}s,s,0):s\in\mathbb C\}$ lies in $M$. Yet if a complex analytic subvariety of $\mathbb C^3$ contains all the $L_\theta$, it contains the whole plane $w=0$. Since that plane is not contained in $M$, no complex analytic subvariety contained in $M$ contains all these lines.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): use the side $r<0$, where $r=|z_1|^2-|z_2|^2-\operatorname{Im}w$; its differential is nonzero along $M$.
- [Complex Hessian](complex-hessian.md): the Levi form restricts the Hermitian form of the mixed complex second derivatives of $r$ to $\sum_j r_{z_j}v_j=0$. Here $r_w=i/2$, so the first two components freely determine a tangent vector. The restricted form has quadratic value $|v_1|^2-|v_2|^2$; both signs occur and its kernel is zero.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): a complex analytic subvariety is locally a common holomorphic zero set near every ambient point; the linked notion describes common zeros of germ representatives.

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): Independent verification: for any fixed $s\ne0$, the slice $\{(z,s,0):z\in\mathbb C\}$ meets the given lines in the circle $|z|=|s|$. Local defining functions restricted to this slice vanish on accumulating circle points, hence vanish on a disc in the slice. At every boundary point of the interior of the intersection the same identity theorem applies to local equations. The interior is thus nonempty, open and closed in the connected slice, so the whole slice belongs to the subvariety.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): the subvariety is relatively closed since locally it is an intersection of zero sets of continuous functions. Passing to $s=0$ therefore includes the remaining slice of $w=0$. Direct substitution puts every $L_\theta$ in $M$, while $(1,0,0)$ is in the plane but not in $M$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.2, printed p. 197, and Figure 6.10, p. 198. The example states the containment of the plane; the slice argument above independently verifies it. For the ambient analytic-set definition see [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182); for the Levi form restricted to complex tangent vectors see [Definition 2.3.5, p. 66](https://www.jirka.org/scv/scv.pdf#page=66).
- Pinned Mathlib gives the [one-variable identity theorem for accumulating zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L206-L214).
