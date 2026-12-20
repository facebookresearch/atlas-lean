# Continuity at limit stages

Let $J$ be a partially ordered set, with an arrow $i\to j$ when $i\le j$, and let $F:J\to C$ be a functor. It is well-order-continuous if the following holds at each nonminimal $m$ that covers no element (for every $j<m$ there is a $k$ with $j<k<m$): the arrows $F(j)\to F(m)$ exhibit $F(m)$ as the colimit over the strict lower interval $j<m$.

Source: Mathlib, [`CategoryTheory.Functor.IsWellOrderContinuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Preorder/WellOrderContinuous.lean#L39 "CategoryTheory.Functor.IsWellOrderContinuous").
