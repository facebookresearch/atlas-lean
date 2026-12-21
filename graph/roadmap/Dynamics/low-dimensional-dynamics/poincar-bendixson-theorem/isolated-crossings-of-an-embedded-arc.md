# Isolated crossings of an embedded planar arc

Let $I,J\subseteq\mathbb R$ be open intervals. Let $s:I\to\mathbb R^2$ be a homeomorphism onto its image $\Sigma=s(I)$ with the subspace topology, and let $u:J\to\mathbb R^2$ be a path. Suppose $u(t_0)=s(r_0)$ for $t_0\in J$ and $r_0\in I$. Assume that $u$ and $s$ are differentiable at $t_0$ and $r_0$, respectively, and that their velocities are transverse:

$$
s'_1(r_0)u'_2(t_0)-s'_2(r_0)u'_1(t_0)\ne0.
$$

Then $t_0$ is isolated among all times when $u$ meets $\Sigma$. That is, there is a $\delta>0$ such that for every $t\in J$,

$$
0<|t-t_0|<\delta\quad\Longrightarrow\quad u(t)\notin\Sigma.
$$

## Depends on

- [The Euclidean plane](plane.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Avoidance of a fixed value near a point where the derivative is bounded below](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/avoidance-of-a-fixed-value-near-a-point.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- The isolation result is derived here. The linked definitions give the conventions for the arc topology and the velocity vectors.
