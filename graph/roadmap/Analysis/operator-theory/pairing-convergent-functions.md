# Pairing two limits along a common filter

Let $X,Y$ be topological spaces, $I$ a set and $\mathcal F$ a filter on $I$. Suppose $u:I\to X$ tends to $x\in X$ along $\mathcal F$ and $v:I\to Y$ tends to $y\in Y$ along the same filter. Then

$$
i\longmapsto (u(i),v(i))
$$

tends to $(x,y)$ along $\mathcal F$ in the product topology. Convergence means that the inverse image of every neighborhood of the limit belongs to the filter.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Filter.Tendsto.prodMk_nhds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Constructions/SumProd.lean#L338-L342).
