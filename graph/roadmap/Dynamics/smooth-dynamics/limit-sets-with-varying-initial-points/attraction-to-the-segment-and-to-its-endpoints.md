# Attraction to the segment and to its endpoints

For the decoupled cubic flow let $L=[-1,1]\times\{0\}$. Here invariance of a nonempty set $S$ means the flow on it exists for all real times and maps $S$ onto itself at each time. For such an $S$, its forward stable set is defined by convergence of the distance to $S$:

$$
W^+(S)=\{p:\lim_{t\to\infty}\inf_{q\in S}\|\Phi(t,p)-q\|=0\}.
$$

Such a set is attracting when its stable set contains a neighborhood of it; in that case the stable set is its basin of attraction.

Then $W^+(L)=\mathbb R^2$, whereas $W^+(\{(-1,0)\})=\{(x,y):x<0\}$ and $W^+(\{(1,0)\})=\{(x,y):x>0\}$. Initial points on the vertical axis thus approach the segment but not either endpoint.

The segment and both endpoint singletons are attracting sets. Of these three sets, only the two singletons are attractors in Teschl’s sense: the flow on each singleton is topologically transitive, but the flow on the segment is not. Here transitivity means that for any two nonempty relatively open subsets $U,V$ of the invariant set there is a time $t\in\mathbb R$ with $\Phi(t,U)\cap V\ne\varnothing$.

## Depends on

- [Decoupled cubic flow in the plane](decoupled-cubic-flow-in-the-plane.md)
- [The Euclidean plane](../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the open sets in the transitivity test are relative to the candidate attracting set.

## Proof depends on

- [Forward uniqueness](../stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md)
- [Solutions trapped in an interval](../stability-of-equilibria/exists-forall-has-deriv-at-mem-icc.md)
- [Limits from fixed initial points in the cubic flow](limits-from-fixed-initial-points-in-the-cubic-flow.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=242), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §8.1, p. 231, example after (8.8), and pp. 232–233, the distinction between an attracting set and a topologically transitive attractor, and the explicit half-plane basins of the two fixed points for (8.3).
