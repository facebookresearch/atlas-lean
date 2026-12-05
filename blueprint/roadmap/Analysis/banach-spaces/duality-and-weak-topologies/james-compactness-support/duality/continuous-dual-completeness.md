# The continuous dual of a normed space is Banach

The continuous dual of any real or complex normed space \(E\) is complete for the operator norm, even when \(E\) is not complete.

## Proof outline

Apply completeness of continuous linear maps with the codomain equal to the complete real or complex scalar field. The continuous dual is that operator space with its operator norm; completeness of the domain is not required.

## Depends on

- [Continuous dual of a topological module](../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Continuous semilinear maps into a complete codomain are complete](../../../../operator-theory/bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean). ContinuousLinearMap.completeSpace and instCompleteSpace, lines 175-183, specialized to scalar codomain; the normed domain is sequential and bounded convergence is the operator norm topology.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Completeness.lean). ofTendstoOfBoundedRange and tendsto_of_tendsto_pointwise_of_cauchySeq, for the bounded-limit and operator-norm Cauchy criteria.
