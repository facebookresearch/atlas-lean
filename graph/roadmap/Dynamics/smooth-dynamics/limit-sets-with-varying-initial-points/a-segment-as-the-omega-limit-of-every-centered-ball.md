# A segment as the omega-limit of every centered ball

Let $B_r(0)\subset\mathbb R^2$ be an open ball of radius $r>0$ centered at the origin. For the decoupled cubic flow, let $\omega_+$ denote the omega-limit along $t\to+\infty$. Then

$$
\omega_+(B_r(0))=[-1,1]\times\{0\}.
$$

This is strictly larger than $\bigcup_{p\in B_r(0)}\omega_+(\{p\})$. Allowing the initial point in the ball to vary with the observation time gives all points on the two connecting trajectories as well as the three equilibria.

## Depends on

- [Decoupled cubic flow in the plane](decoupled-cubic-flow-in-the-plane.md)
- [Limits along a time filter](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/omega-limit-sets/limits-along-a-time-filter.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Limits from fixed initial points in the cubic flow](limits-from-fixed-initial-points-in-the-cubic-flow.md)
- [Scalar exponential solution](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): $e^{-t}\to0$. For $(a,b)\in B_r(0)$ this controls the vertical coordinate uniformly, since $|b e^{-t}|\le r e^{-t}$.

## Expansion

Attach a proof of the two inclusions in Teschl’s stated formula (8.4), §8.1, pp. 229–230: bound the late-time images of the entire ball, and construct varying initial points that reach each interior point of the segment. The example states the set equality without giving those estimates or preimages.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=241), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §8.1, pp. 229–230, (8.2)–(8.5) and the description of the connecting orbits after (8.5).
