# Work and storage of the Needleman–Wunsch sweep

Let $x$ and $y$ be sequences of positive lengths $m$ and $n$, with the integer substitution scores $\sigma$ and gap score $g$ of the [Needleman–Wunsch score](pairwise-sequence-alignment/nw-score.md). Run the sweep of [Work and storage for the Needleman–Wunsch score](work-and-storage-for-the-needleman-wunsch-score.md), in either traversal order, and measure its trace in the [alignment table cost model](alignment-table-cost-model.md).

The sweep returns $F(m,n)$, which is the Needleman–Wunsch score of $x$ and $y$. Its cell work is exactly $(m+1)(n+1)$, one evaluation for each position of the grid, and its table storage is exactly $2(1+\min(m,n))$ score slots. In particular the cell work is $\Theta(mn)$ and the table storage is $O(\min(m,n))$, with a constant number of scalar temporaries counted separately.

## Depends on

- [Work and storage for the Needleman–Wunsch score](work-and-storage-for-the-needleman-wunsch-score.md), for the sweep whose cost this bounds
- [Work and storage for an alignment table](alignment-table-cost-model.md), for cell work and table storage
- [Needleman–Wunsch score](pairwise-sequence-alignment/nw-score.md)

## Proof depends on

- [One row of the Needleman–Wunsch table](pairwise-sequence-alignment/next-row-eq.md), for the values a row update computes
- [The table computes the optimal global alignment score](pairwise-sequence-alignment/nw-tab-eq-nw-score.md), for equality with the optimal score

## Sources

- *Notes on Dynamic-Programming Sequence Alignment*, Pennsylvania State University, Fall 2001 course notes, p. 3, Figure 3, lines 1–11, for the sweep over the prefix grid, and the first paragraph after Figure 3 for reuse of two rows.
- Bonnie Berger (lecturer), Yuriy Brun (scribe), Alexander Ihler (editor), *Global Sequence Alignment*, MIT 18.417, Lecture 2, 13 September 2001, p. 2-5, first bullet following Figure 2.1, for the row and column traversal options, and p. 2-6, opening paragraphs, for constant work per cell and keeping two rows or two columns for the score alone.
