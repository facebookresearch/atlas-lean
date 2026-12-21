# Box-additive maps

Fix a bounding box $I$ (or impose no upper bound) and an additive commutative monoid $M$. A box-additive map is a function from coordinate boxes to $M$ such that for every box $J≤I$ and every finite partition of $J$ into boxes, the sum of the values on the pieces equals the value on $J$.

## Idea

Subdividing a cell changes neither its total volume nor the value of any other box-additive quantity. Nothing is required of a box outside the chosen bound.

## Statements

- [Additivity over every finite partition of a subbox](additivity-over-every-finite-partition-of-a-subb.md) (`BoxIntegral.BoxAdditiveMap`)

## In Mathlib

- [Euclidean volume acting by scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Partition/Measure.lean#L140 "BoxIntegral.BoxAdditiveMap.volume") (`Analysis/BoxIntegral/Partition/Measure`)
