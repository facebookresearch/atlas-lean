# A weak*-continuous functional is bounded on a finite-evaluation neighborhood

Let E be a real normed space and \(\Phi:E^*\to\mathbb R\) real-linear and continuous for \(\sigma(E^*,E)\). There are \(x_1,\ldots,x_n\in E\) and \(\delta>0\) such that \(|\ell(x_i)|<\delta\) for every i implies \(|\Phi(\ell)|<1\). The finite family may be empty.

## Proof outline

The preimage of (-1,1) is a weak* zero-neighborhood. In the induced product topology, a finite cylinder of evaluation neighborhoods lies inside it. Take the minimum of the finitely many positive radii; for an empty family use any positive radius.

## Depends on

- [Weak-star topology on the continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on



## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean). WeakDual as the evaluation-induced topology and its finite product-neighborhood basis.
