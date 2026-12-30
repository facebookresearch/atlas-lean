# Work and storage for the Needleman–Wunsch score

Let $x$ and $y$ be sequences of positive lengths $m$ and $n$. Use an integer score $\sigma(a,b)$ for a pair of letters, with the letter of $x$ first, and a fixed integer $g$ for each gap column. Compute only the optimal global alignment score.

Use the prefix table $F(i,j)$ for $0\le i\le m$ and $0\le j\le n$, with letters numbered from one and boundary values $F(i,0)=ig$ and $F(0,j)=jg$. At an interior position set

$$
F(i,j)=\max\{F(i-1,j)+g,\ F(i,j-1)+g,\ F(i-1,j-1)+\sigma(x_i,y_j)\}.
$$

Reserve exactly two score buffers of $1+\min(m,n)$ slots each and no other table storage. Fill each entry once. If $n\le m$, initialize row zero in one buffer and fill successive rows from left to right in the other. Otherwise initialize column zero and fill successive columns from top to bottom. In either case, exchange the roles of the buffers after each completed row or column, overwriting the older values on the next pass. Keep only a constant number of scalar temporaries. Always evaluate $\sigma(x_i,y_j)$ in that order.

## Depends on

- [Work and storage for an alignment table](alignment-table-cost-model.md)
- [Needleman–Wunsch score](pairwise-sequence-alignment/nw-score.md)

## Proof depends on

- [One row of the Needleman–Wunsch table](pairwise-sequence-alignment/next-row-eq.md), for the values computed by a row update, not its cost.
- [The table computes the optimal global alignment score](pairwise-sequence-alignment/nw-tab-eq-nw-score.md), for equality with the optimal score, not time or storage bounds.

## Expansion

In the alignment table cost model, include the grid size and a bound on work per position independent of the sequence lengths in the time estimate. Prove the following target: the specified algorithm should return $F(m,n)$ in time $\Theta(mn)$ with peak table storage $O(\min(m,n))$.

## Sources

- [*Notes on Dynamic-Programming Sequence Alignment*](https://globin.bx.psu.edu/courses/fall2001/DP.pdf), Pennsylvania State University, Fall 2001 course notes, p. 3, Figure 2 and Figure 3, lines 1–11, for the additive column scores and prefix grid, and the first paragraph after Figure 3 for reuse of two rows.
- Bonnie Berger (lecturer), Yuriy Brun (scribe), Alexander Ihler (editor), [*Global Sequence Alignment*](https://courses.csail.mit.edu/18.417/fall01/lecture-02.pdf), MIT 18.417, Lecture 2, 13 September 2001, p. 2-5, first bullet following Figure 2.1, for the row and column traversal options, and p. 2-6, opening paragraphs, for constant work per cell and keeping two rows or two columns for the score alone.
