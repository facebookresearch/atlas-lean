# Continuity of the left action on a coset space

Let $G$ be a group with a topology for which multiplication is jointly continuous, and $H\le G$ any subgroup. The action $G\times(G/H)\to G/H$, $(g,xH)\mapsto gxH$, is jointly continuous. Closedness and normality of $H$ are not needed.

## Proof sketch

The projection G→G/H is an open quotient map. Its product with the identity on G is quotient, and composing the proposed action with that product gives the continuous map (g,x)↦gxH. The implementation descends this composite through the product quotient-map criterion.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean), lines46–70.
