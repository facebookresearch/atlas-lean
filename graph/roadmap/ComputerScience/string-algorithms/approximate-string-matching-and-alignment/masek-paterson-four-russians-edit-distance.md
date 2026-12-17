# Masek–Paterson four-Russians edit distance

Masek and Paterson compute the edit distance of two strings of lengths $n \ge m$ over a finite alphabet in $O(n \cdot \max(1, m/\log n))$ steps when all operation costs are integer multiples of one positive real, by tabulating the effect of every small block of the dynamic-programming table in advance.

**Theorem (Masek and Paterson, 1980).** Fix a finite alphabet $\Sigma$ and a real number $r > 0$, and costs $\delta_{\mathrm{del}}(a) > 0$, $\delta_{\mathrm{ins}}(a) > 0$ and $\delta_{\mathrm{sub}}(a, b) > 0$ ($a \ne b$) for deleting, inserting and replacing symbols, all positive integer multiples of $r$ (a matching pair costs $0$). The edit distance of two strings is the minimum total cost of an alignment (trace) of them, in which each symbol of the first string is deleted, kept or replaced by exactly one symbol of the second and the remaining symbols of the second are inserted; when the costs satisfy the closure conditions $\delta_{\mathrm{sub}}(a, c) \le \delta_{\mathrm{sub}}(a, b) + \delta_{\mathrm{sub}}(b, c)$ and $\delta_{\mathrm{sub}}(a, b) \le \delta_{\mathrm{del}}(a) + \delta_{\mathrm{ins}}(b)$ (and the analogous inequalities for deletions and insertions), this equals the minimum total cost of an arbitrary sequence of operations. There is an algorithm on a random-access machine (uniform cost) that, given strings $x \in \Sigma^n$ and $y \in \Sigma^m$ with $1 \le m \le n$, computes their edit distance in

$$
O\Big(n \cdot \max\Big(1, \frac{m}{\log n}\Big)\Big)
$$

steps for $n \ge 2$ (and $O(1)$ steps for $n = 1$), the constant depending on $\Sigma$ and the costs. Both hypotheses, a finite alphabet and costs that are integer multiples of one number, are needed for the method to achieve this bound.

## Expansion

In the standard dynamic-programming table $D(i, j)$ of edit distances between prefixes, adjacent entries differ by an amount between $-c$ and $c$ that is an integer multiple of $r$, where $c$ is the largest single-operation cost, so each difference takes one of a constant number of values. Partition the table into $t \times t$ blocks with $t = \Theta(\log n)$ small enough. The bottom row and right column of differences of a block are determined by its top row and left column of differences together with the $t$ symbols of $x$ and the $t$ symbols of $y$ indexing the block. The number of such inputs is $(|\Sigma|^2 \cdot \kappa^2)^t$ for a constant $\kappa$, which is at most $n^{1/2}$, say, for a suitable constant in $t$; all blocks are precomputed in $o(n)$ time.

The main pass then processes the $O(nm/t^2)$ blocks, each by a table lookup on a packed index, and reads the edit distance off by summing differences along the last row and column, taking $O(t)$ per block boundary: $O(nm/t)$ in total, that is $O(nm/\log n)$, plus $O(n)$ for reading the input.

Key unstated prerequisites needed before this node is ready for formalization:

- The edit-distance dynamic program with general operation costs and its row-by-row recurrence.
- Bounded-difference lemma: adjacent table entries differ by an integer multiple of $r$ of absolute value at most the largest operation cost.
- Block locality: the output differences of a $t \times t$ block depend only on its input differences and the $2t$ symbols indexing it.
- Encoding block inputs as integers and the counting bound on the number of distinct blocks for $t = \Theta(\log n)$.

## Depends on

- [Edit distance under general letter costs](../edit-distance-with-general-costs/general-cost-edit-distance.md)

## Proof depends on

- [Edit distance under general letter costs](../edit-distance-with-general-costs/general-cost-edit-distance.md)
- [Edit distance algorithm](../edit-distance/edit-distance.md)

## Sources

- W. J. Masek and M. S. Paterson, "A faster algorithm computing string edit distances", Journal of Computer and System Sciences 20(1) (1980), 18–31, [https://doi.org/10.1016/0022-0000(80)90002-1](https://doi.org/10.1016/0022-0000(80)90002-1) (main theorem, $O(n \cdot \max(1, m/\log n))$ steps for a finite alphabet and costs that are integral multiples of a single positive real, stated in Section 1 with the cost conventions of the paper's preliminaries).
