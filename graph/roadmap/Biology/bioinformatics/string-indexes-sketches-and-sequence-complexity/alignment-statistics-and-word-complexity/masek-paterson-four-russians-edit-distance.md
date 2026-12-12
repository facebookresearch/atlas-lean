# Masek-Paterson four-Russians algorithm for edit distance

The edit distance between two strings of length n over a finite alphabet with integer costs can be computed in O(n^2/log n) time by tiling the dynamic-programming table with small blocks whose behaviour is precomputed.

Let $s,t$ be strings of length $n$ over a fixed finite alphabet $\Sigma$, and let the costs of insertions, deletions and substitutions form a fixed table of nonnegative integers (or rationals with a common denominator), not part of the input size. The edit distance $D(s,t)$ is computed by the Wagner–Fischer recurrence on an $(n+1)\times(n+1)$ table; the model is a RAM with words of $\Theta(\log n)$ bits.

**Theorem (Masek–Paterson, 1980).** Under the hypotheses above, $D(s,t)$ can be computed in time

$$
O\Big(\frac{n^2}{\log n}\Big),
$$

Table rows are encoded by bounded differences of adjacent entries; blocks of side a sufficiently small constant times $\log n$ (depending on $\lvert\Sigma\rvert$ and the costs) have few possible inputs, so all of them are precomputed in $o(n^2/\log n)$ time, and the table is assembled from blocks (the four-Russians technique).

## Depends on

- [The Wagner-Fischer recurrence for general costs](../../../../ComputerScience/string-algorithms/edit-distance-with-general-costs/wagner-fischer-general-costs.md)

## Proof depends on

- [The Wagner-Fischer recurrence for general costs](../../../../ComputerScience/string-algorithms/edit-distance-with-general-costs/wagner-fischer-general-costs.md)
- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Edit-distance dynamic programming and difference encoding of rows.
2. Precomputation of all t x t block transitions for t ~ log n.
3. Assembly of the table from blocks and the O(n^2/log n) bound.

## Sources

- [W. J. Masek and M. S. Paterson, *A faster algorithm computing string edit distances*, Journal of Computer and System Sciences (1980)](https://doi.org/10.1016/0022-0000(80)90002-1)
