# Charts on the total space of a fibre bundle

Let $B$ be a topological space that is a charted space modelled on a topological space $H_B$, let $F$ be a topological space, and let $E\to B$ be a fibre bundle with fibre $F$, with given topologies on its total space and on each fibre. Then the total space is a charted space modelled on $H_B\times F$, as follows.

- The chart at a point $p$ over $b=\pi(p)$ is the chosen trivialization of $E$ at $b$, with values in $B\times F$, followed by the product of the chart of $B$ at $b$ with the identity of $F$.
- The atlas consists of all composites of a trivialization in the bundle's trivialization atlas with a product chart $c\times\mathrm{id}_F$, where $c$ is a chart in the atlas of $B$.

## Sources

- Mathlib, [`FiberBundle.chartedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L102 "FiberBundle.chartedSpace").
