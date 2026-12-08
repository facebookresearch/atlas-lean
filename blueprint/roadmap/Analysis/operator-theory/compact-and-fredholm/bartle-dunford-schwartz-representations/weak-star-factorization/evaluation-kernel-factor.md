# Finite evaluation kernels lie in the functional kernel

If a real-linear \(\Phi:E^*\to\mathbb R\) is bounded in absolute value by1 whenever \(|\ell(x_i)|<\delta\) for a finite family and \(\delta>0\), then \(\ell(x_i)=0\) for all i implies \(\Phi(\ell)=0\).

## Proof outline

Every scalar multiple of such an ell remains in the same neighborhood. If Phi(ell) were nonzero, multiplying ell by a sufficiently large real scalar would contradict the fixed bound.

## Depends on

- [Weak-star topology on the continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on



## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean). Finite-evaluation neighborhood plus real linearity; the bounded-kernel deduction.
