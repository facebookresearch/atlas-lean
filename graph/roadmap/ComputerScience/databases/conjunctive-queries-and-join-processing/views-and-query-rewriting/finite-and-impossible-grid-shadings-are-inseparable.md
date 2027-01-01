# Finite and impossible grid shadings are recursively inseparable

Take $\mathbb N=\{0,1,2,\ldots\}$. A square grid has vertex set $\{0,\ldots,k\}^2$ for an integer $k\ge 1$, or $\mathbb N^2$ in the infinite case. Its horizontal edges go from $(i,j)$ to $(i+1,j)$ and its vertical edges from $(i,j)$ to $(i,j+1)$ whenever both endpoints are in the grid. Write $H,V$ for these two orientations.

An instance $I=(\mathcal S,\mathcal F)$ consists of a finite set $\mathcal S$ of shades containing distinct shades gray and black, and a set $\mathcal F\subseteq(\{H,V\}\times\mathcal S)^2$ of forbidden ordered pairs of oriented shades. A proper shading assigns each edge a shade in $\mathcal S$, with three requirements:

1. The horizontal edge out of $(0,0)$ is gray.
2. In a finite square, the vertical edge from $(k,k-1)$ to $(k,k)$ is black. There is no corresponding requirement on the infinite grid.
3. No directed walk of length two has its successive oriented shades in $\mathcal F$.

Let $\mathcal A$ be the instances with a proper shading of at least one finite square. Let $\mathcal B$ be the instances with no proper shading of any square, finite or infinite.

**Lemma.** With instances encoded by finite tables, $\mathcal A$ and $\mathcal B$ are recursively inseparable. That is, no decidable set of instances contains $\mathcal A$ and is disjoint from $\mathcal B$.

## Proof sketch

Section 5 invokes a standard machine-simulation argument. Here is how to implement it with the restriction that the rules can inspect only two consecutive edges. Give each edge a shade recording the proposed finite states at its two endpoints. Forbid a pair of consecutive edges if their records disagree at the shared vertex. At every vertex with both an incoming and an outgoing edge, this makes all the endpoint records agree: compare every incoming edge to any outgoing edge, and vice versa. One can also impose an orientation-specific test on a single edge by forbidding every consecutive pair containing that edge type. Every edge in the grids under consideration lies on a directed walk of length two.

To construct the finite states, encode the tape symbols and head states of a given machine in a radius-one update rule: the next state of a tape cell depends only on that cell and its two neighbors. A head returning $1$ initiates a spreading accepting symbol; the update at a head returning $0$ is undefined. This partial rule can be compared to a total rule that instead leaves a rejecting head inert and never creates an accepting symbol from it. The blank state away from the head is quiescent, meaning that three blank inputs yield a blank output.

Put the computation seed at $(1,0)$ and use column $0$ as a dummy column. In the computation region $i\ge 1$, put $t=i-1+j$ and $x=i-1-j$. At even $t$, the state at $x$ gives the tape symbol and any head at cell $x/2$; at odd $t$, the state at $x$ stores the pair of states at positions $x-1$ and $x+1$ from the preceding even layer. The next even layer combines the two overlapping pairs to apply the radius-one rule. In these coordinates the two parents of a vertex are its west and south neighbors. A vertex records the two parent outputs, and the single-edge tests compare these records with the actual parent outputs. Finite boundary flags mark the left column of the computation and its bottom row: a vertical step preserves the left flag and leaves the bottom row, and a horizontal step preserves the bottom flag and leaves the left column. The gray edge fixes the seed and its flags. On either axis a missing parent is assigned the quiescent output of the preceding layer, a blank state or a pair of blanks according to parity. This is the correct exterior value because the blank initial tape outside the seed can change by at most one position per layer. All tests are on finite states and so give an effective finite forbidden-pair table.

Choose black to record the edge from an interior even-layer accepting state to an interior odd-layer pair of accepting states, with their recorded parents also accepting. If the machine returns $1$, then for every sufficiently large $k$ the computation supplies a shading of the finite square with that record on its upper-right vertical edge: the positions at $(k,k-1)$ and $(k,k)$ have $x=0$ and $x=-1$, respectively, and the accepting symbol eventually fills these positions and their immediate predecessors. If the machine returns $0$, every legal computation region agrees with the total simulation on the vertices for which it has consistent records, by induction from the seed along the west and south dependencies. The source $(k,k-1)$ of the black edge has consistent records and cannot be accepting, so no finite square works. An infinite shading is impossible because it contains the vertex where the partial update at the rejecting head is undefined. Thus the construction sends the machines returning $1$ into $\mathcal A$ and those returning $0$ into $\mathcal B$. A decidable separator would pull back to a decidable separator of the machine output sets.

## Depends on

- [The empty-tape output sets are recursively inseparable](empty-tape-output-sets-are-recursively-inseparable.md) — terminology for recursive inseparability.

## Proof depends on

- [The empty-tape output sets are recursively inseparable](empty-tape-output-sets-are-recursively-inseparable.md) — the machine separation lemma.

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>, Definitions 5.2–5.4 and Lemma 5.2. The paper invokes Lemma 5.1 and leaves the standard simulation implicit; the sketch spells out the local encoding.
