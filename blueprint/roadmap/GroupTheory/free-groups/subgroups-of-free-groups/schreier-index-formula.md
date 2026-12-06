# Schreier index formula

Let $F$ be free on a finite basis with $k$ elements and let $H\le F$ have finite index $n=[F:H]$. Then $H$ has a finite free basis, whose size $r$ satisfies

$$r+n=nk+1.$$

Equivalently $r=1+n(k-1)$ with the subtraction taken in the integers. This formulation includes $k=0$: then $F=H=1$, $n=1$ and $r=0$.

## Depends on

- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md), for $[F:H]$

- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Reuse the [Nielsen–Schreier theorem](../free-groups-and-actions-on-trees/nielsen-schreier-theorem.md) for freeness; separate the count of vertices and edges in the finite-index Schreier graph and the maximal-tree basis count. Avoid truncated natural subtraction at rank zero.

## Sources

- nLab, [Nielsen–Schreier theorem, revision 24](https://ncatlab.org/nlab/revision/Nielsen-Schreier+theorem/24), Statement and topological proof of the Schreier index formula.
- George D. Torres, *Combinatorial Group Theory*, Spring 2021, [author-hosted notes](https://web.ma.utexas.edu/users/gdavtor/notes/comb_group_theory.pdf), Proposition 2.6 (the Schreier index formula and its covering-graph proof).
