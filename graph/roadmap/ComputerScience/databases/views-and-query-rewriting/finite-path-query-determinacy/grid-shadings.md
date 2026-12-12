# Proper shadings of square grids

Definition 5.4 specifies an instance $I=(S,F)$ by a set of shades $S$ containing the two distinct shades gray and black and a set $F$ of ordered pairs of labels from $\{H,V\}\times S$. For the reduction to finite path languages and the grid-size bound, restrict $S$ to a **finite palette**; Definition 5.4 itself says only “a set of shades”. The square grid has vertex set $\{0,\ldots,k\}^2$ for a positive integer $k$, or $\mathbb N^2$. Its edges go one step right or one step up whenever the endpoint belongs to the grid.

A proper shading gives each horizontal edge a label $(H,s)$ and each vertical edge a label $(V,s)$, with $s\in S$. The bottom-left horizontal edge is gray. The upper-right vertical edge, when it exists, is black. No directed path of length two has its ordered pair of labels in $F$.

Let $\mathcal A$ consist of the instances with a proper shading of **some finite** square grid. Let $\mathcal B$ consist of the instances with a proper shading of **no** square grid, finite or infinite.

## Depends on

- [Labeled directed graph](../../../../GraphTheory/directed-graphs/labeled-directed-graphs/labeled-digraph.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Definitions 5.3–5.5, Figure 1 and the definitions of $\mathcal A,\mathcal B$, p. 15:8.
