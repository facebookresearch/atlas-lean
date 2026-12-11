# Bounded-overlap chains in a John domain

Let $n\ge2$ and let $\Omega\subset\mathbb R^n$ be a bounded John domain with center $x_0$ and constant $c_J$. Put $r_0=\tfrac14\operatorname{dist}(x_0,\partial\Omega)$. A single number $M=M(n,c_J)$ works for all $x\in\Omega$: starting with $B_0=B(x_0,r_0)$ one can choose open balls $B_i=B(x_i,r_i)\subset\Omega$, $i\ge0$, of positive radii, such that

- $|B_i\cup B_{i+1}|\le M|B_i\cap B_{i+1}|$ for consecutive balls;
- $\operatorname{dist}(x,B_i)\le Mr_i$, with $x_i\to x$ and $r_i\to0$;
- each point of $\Omega$ belongs to at most $M$ of the balls.

Here $|A|$ is Lebesgue measure and $\operatorname{dist}(x,B)=\inf_{z\in B}|x-z|$. The chain approaches $x$; its balls need not contain $x$.

## Depends on

- [Bounded John domain](bounded-john-domain.md): the center lies inside the domain and the paths obey the displacement condition.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the initial ball and every successor lie in the domain.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the overlap condition compares the Lebesgue volumes of the union and intersection in $\mathbb R^n$.

## Proof depends on

- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): For $x\notin B(x_0,2r_0)$, the path from the current center toward $x$ crosses the current sphere; the last-exit recursion is Kinnunen’s construction for this far case.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the set of crossing times is compact, so the last crossing supplies the next center; its new radius is $|x-x_{i+1}|/(4c_J)$.
- [Volumetric covering bound for Euclidean balls](../../../banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md): In the far-case recursion the later centers avoid the earlier balls, giving a packing bound for balls through a common point. The near-center case needs a separate construction.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.4, “Sobolev inequalities on domains”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=144), Department of Mathematics, Aalto University, 2026, §5.4, proof of Theorem 5.33, pp. 141–142: the fixed base ball, properties (1)–(3), and the construction outside the doubled base ball. The proof for points inside the doubled base ball is posed as an exercise in the paragraph after property (3) on p. 142. The all-point chain is stated in the proof; the separate near-center construction in the PR is not in the notes.
