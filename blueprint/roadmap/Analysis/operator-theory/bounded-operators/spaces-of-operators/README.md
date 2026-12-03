# Complete spaces of continuous linear maps

Let \(k_{1}\),\(k_{2}\) be normed fields, \(\sigma\):\(k_{1}\)→\(k_{2}\) a ring homomorphism, \(E\) an additive commutative \(k_{1}\)-module with a sequential topological additive-group topology and continuous scalar multiplication, and \(F\) a complete uniform additive commutative \(k_{2}\)-module with continuous scalar multiplication. The continuous \(\sigma\)-semilinear maps \(E\)→\(F\) form a complete uniform space for uniform convergence on \(k_{1}\)-von-Neumann-bounded subsets of \(E\). In particular, for normed spaces \(E\),\(F\) over \(\mathbb{R}\) or \(\mathbb{C}\) and complete \(F\), the bounded linear maps \(L(E,F)\) are complete for the operator norm; \(E\) need not be complete.

## Idea

Uniform control on bounded sets allows pointwise limits to remain continuous. A normed domain supplies the required sequential topology; operator-norm completeness depends on the codomain rather than on completing the domain.

## Statements

- [Continuous semilinear maps into a complete codomain are complete](continuous-linear-maps-complete.md)

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ContinuousLinearMap.instCompleteSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean#L180).
