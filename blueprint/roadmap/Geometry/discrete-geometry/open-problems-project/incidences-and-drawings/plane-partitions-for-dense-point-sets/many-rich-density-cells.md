# Many cells in the density grid are rich

In the $k$ by $k$ grid from the density-cell occupancy bound, call a cell **rich** if it contains at least $n/(3k^2)$ of the $n$ sites. Under the hypotheses of that bound, at least $k^2/(3\alpha^2)$ cells are rich. A rich cell therefore contains at least $\lceil n/(3k^2)\rceil$ sites.

## Depends on

- [Occupancy bound for a cell in the density grid](occupancy-bound-for-a-density-cell.md), for the grid and the parameters $n,k,\alpha$.

## Proof depends on

- If the number $r$ of rich cells were less than $k^2/(3\alpha^2)$, then $r$ times the occupancy cap $2\alpha^2n/k^2$ would be less than $2n/3$. There are at most $k^2$ other cells, each containing less than $n/(3k^2)$ points. As each site belongs to exactly one cell, these bounds would account for less than $n$ sites.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:4, Lemma 9.
