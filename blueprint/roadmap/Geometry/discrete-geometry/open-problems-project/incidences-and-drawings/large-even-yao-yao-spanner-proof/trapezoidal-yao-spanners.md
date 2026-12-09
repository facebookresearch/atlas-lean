# Stretch bound for the trapezoidal Yao graph away from grid rays

Let $k>24$ be an integer and $P$ a finite set of distinct planar sites that [avoid the grid rays](trapezoidal-yao-graph.md) for $k$ sectors. Resolve outgoing distance ties and trapezoidal contact ties by the same fixed site priority at each apex. Then the undirected graph underlying $TY_k(P)$ is a geometric $\tau_k$-spanner, where

$$
\tau_k=\bigl(1-2\sin(\pi/k+\pi/8)\bigr)^{-1}.
$$

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), including the grid-ray condition and the critical-arc rule.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

- [Stretch bound for the overlapping Yao graph](overlapping-yao-spanners.md). The comparison in Lemma 10 uses a shape on the starting ray of an overlapping sector and a reflected shape on its ending ray. Both rays belong to the grid. The critical-arc directions cover that sector because $2\theta\geq\gamma\geq\pi/2$.
- For an overlapping Yao choice $uv$, let $r=\|u-v\|$ and use the shape whose critical arc contains $v$ at scale $r$. The angular width of each shape is at most $\pi/2$ from its baseline, so this shape lies in the closed sector. Since no site lies on a grid ray, the far boundary of the half-open sector cannot supply a blocker. Any other contact at a scale at most $r$ is at distance at most $r$ from $u$ and inside the sector. It cannot be closer than $v$; equality forces that contact to be on the radius-$r$ arc at scale $r$. The same priority selects $v$ from those contacts.
- Thus each overlapping choice supplies a trapezoidal edge under these hypotheses, and the overlapping graph's stretch bound transfers. This comparison does not assert arc inclusion on sector boundaries or for independent, conflicting tie choices. It is also not a comparison with the incoming-pruned graph $YY_k$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §3, Lemma 10 and Figure 4, pp. 62:7–62:8. The stated comparison makes explicit the boundary exclusion and the compatible choices used in that argument.
