# Piecewise linear functions on a fan

Let $V$ be a finite-dimensional real vector space with its usual topology. A fan $\Phi$ here
is a finite collection of pointed polyhedral cones in $V$ containing every face of each of
its cones. The intersection of any two cones in $\Phi$ must be a face of each. Give the
support $|\Phi|$, the union of the cones, the subspace topology from $V$.

In the real vector space $C(|\Phi|,\mathbb R)$ of continuous functions with pointwise
operations, consider the following two sets:

- $P(\Phi)$ consists of the functions $f$ for which each cone $\sigma$ of $\Phi$ admits a
  linear functional $u_\sigma:V\to\mathbb R$ with $f(x)=u_\sigma(x)$ for all $x\in\sigma$.
- $L(\Phi)$ consists of the restrictions to $|\Phi|$ of single linear functionals
  $u:V\to\mathbb R$.

These are vector subspaces with $L(\Phi)\subseteq P(\Phi)$. In the quotient space

$$
A^1(\Phi)=P(\Phi)/L(\Phi),
$$

two functions $f,g\in P(\Phi)$ represent the same class precisely when $f-g$ agrees with
one linear functional on all of $|\Phi|$. If the support is empty, both function spaces
consist of the empty function and the quotient is zero.

## Depends on

- [Polyhedral cone](../../polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/polyhedral-cone.md), in coordinates on $V$.
- [Pointed polyhedron](../../polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-pointed.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), on the support.
- [Bundled continuous maps](../../../Topology/function-spaces/continuous-maps-and-evaluation/bundled-continuous-maps.md)
- [Submodule](../../../Algebra/modules/submodule.md), over the real numbers.
- [Quotient module](../../../Algebra/modules/quotient-module.md), for the classes modulo $L(\Phi)$.

## Proof depends on

- [Precomposition as a continuous linear map](../../../Topology/function-spaces/continuous-maps-and-evaluation/precomposition-as-a-continuous-linear-map.md), for restriction of linear functionals to the support.

## Sources

The subspace and class descriptions are derived here from the displayed definitions and the
quotient module construction.
