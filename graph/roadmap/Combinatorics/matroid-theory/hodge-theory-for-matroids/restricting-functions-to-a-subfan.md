# Restricting piecewise linear functions to a subfan

Let $\Sigma$ be a finite fan of pointed polyhedral cones in a finite-dimensional real vector
space $V$ with its usual topology. Let $\Delta$ be a **subfan** of $\Sigma$: it is itself a
fan in $V$, and each of its cones belongs to $\Sigma$. Write $j:|\Delta|\to|\Sigma|$ for
the inclusion of the supports, each with the subspace topology from $V$.

For either fan $\Phi$, let $P(\Phi)$ consist of continuous real functions on the support
that agree on each cone with a linear functional on $V$, possibly different on different
cones. Let $L(\Phi)$ consist of the restrictions of single linear functionals on $V$.
Restriction defines a real linear map

$$
r:P(\Sigma)\longrightarrow P(\Delta),\qquad r(f)=f\circ j,
$$

and $r(L(\Sigma))\subseteq L(\Delta)$.

## Depends on

- [Piecewise linear functions on a fan](piecewise-linear-functions-on-a-fan.md), for the fans, their supports and the two subspaces.

## Proof depends on

- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), for continuity of $j$.
- [Precomposition as a continuous linear map](../../../Topology/function-spaces/continuous-maps-and-evaluation/precomposition-as-a-continuous-linear-map.md), applied to $j$ and real-valued functions.

## Sources

The restriction properties are derived here from the definitions and the linked precomposition map.
