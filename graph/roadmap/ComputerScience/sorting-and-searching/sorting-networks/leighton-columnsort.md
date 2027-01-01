# Leighton's columnsort

Leighton's columnsort sorts $n = rs$ keys arranged in an $r \times s$ matrix, with $r$ even, $s$ dividing $r$ and $r \ge 2s^2$, using four rounds of column sorts interleaved with four fixed permutations, so sorting $n$ keys reduces to a constant number of rounds of sorting sets of $O(n^{2/3})$ keys.

**Theorem (Leighton, 1985).** Let $r, s \ge 1$ be integers with $r$ even, $s \mid r$ and $r \ge 2s^2$, and let $n = rs$ keys from a totally ordered set be placed in an $r \times s$ matrix. Columnsort performs the following eight steps, where sorting a column means arranging its entries in nondecreasing order from top to bottom:

1. sort every column;
2. *transpose*: read the entries in column-major order (down the first column, then the second, ...) and write them back in row-major order (along the first row, then the second, ...), so that each column becomes $r/s$ consecutive rows;
3. sort every column;
4. apply the inverse of the permutation of step 2;
5. sort every column;
6. *shift*: move every entry down by $r/2$ positions in column-major order, forming an $r \times (s+1)$ matrix whose first $r/2$ positions are filled with $-\infty$ and whose last $r/2$ positions are filled with $+\infty$;
7. sort every column;
8. undo the shift of step 6, discarding the padding.

After step 8 the matrix is sorted in column-major order, for every input. Consequently, for every $n \ge 1$, $n$ keys can be sorted by four rounds of independent sorts of sets of at most $r$ keys together with fixed permutations, where $r = O(n^{2/3})$: take $s = \max\{1, \lfloor (n/2)^{1/3} \rfloor\}$, let $r$ be the least even multiple of $s$ with $r \ge \max\{2s^2, \lceil n/s \rceil\}$, pad the input with $rs - n$ copies of a key larger than every input key, and discard the padding after sorting.

## Expansion

Every step is either a fixed permutation of positions or a collection of column sorts, and each column sort can be realized by a sorting network, so columnsort is an oblivious comparator network on the $n$ keys; by the $0$-$1$ principle it suffices to prove correctness for inputs of $0$s and $1$s. Call a region clean if it is all $0$s or all $1$s. After step 1 each column is a block of $0$s above a block of $1$s. Step 2 turns each column into $r/s$ consecutive rows (an integer because $s \mid r$), and within each such group only the row containing the $0 \to 1$ transition can be dirty; so after step 3 the matrix consists of clean rows of $0$s at the top, clean rows of $1$s at the bottom, and at most $s$ dirty rows between them. Step 4 maps each clean row to a clean segment of $s$ consecutive positions in column-major order, so after step 4, read in column-major order, the matrix is sorted except for one interval of at most $s^2$ consecutive positions.

Since $s^2 \le r/2$, that interval either lies inside one column, which step 5 sorts, or consists of a suffix of one column and a prefix of the next of total length at most $r/2$. In the second case step 5 keeps the transition of the first column within its bottom half and that of the second within its top half, step 6 places both halves in a single column (the shift by $r/2$ is an integer because $r$ is even), step 7 sorts it, and step 8 restores the positions. Leighton's original analysis allows the slightly weaker height condition $r \ge 2(s-1)^2$ by a finer counting argument; the dirty interval after step 4 can then be longer than $(s-1)^2$ (for $r = 4$, $s = 2$ and every column equal to $(0,1,1,1)$ it has length $2$), so that sharper condition is not used here.

Key unstated prerequisites needed before this node is ready for formalization:

- The $0$-$1$ principle: a comparator network that sorts all $0$-$1$ inputs sorts all inputs.
- Existence of a sorting network for each column (any fixed $r$), so that columnsort is an oblivious comparator network.
- The clean-row lemma after step 3 and the bound of $s^2$ on the dirty interval after step 4, followed by the half-column argument for steps 5–8.

## Depends on

None.

## Proof depends on

- [The 0-1 principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)

## Sources

- T. Leighton, "Tight bounds on the complexity of parallel sorting", *IEEE Transactions on Computers* C-34(4) (1985), 344–354, [https://doi.org/10.1109/tc.1985.5009385](https://doi.org/10.1109/tc.1985.5009385) (the columnsort algorithm and its original correctness argument).
- G. Chaudhry and T. H. Cormen, "Stupid columnsort tricks", Dartmouth College Department of Computer Science, Technical Report TR2003-444 (2003), [https://www.cs.dartmouth.edu/~thc/cs191/Stupid%20Columnsort%20Tricks.pdf](https://www.cs.dartmouth.edu/~thc/cs191/Stupid%20Columnsort%20Tricks.pdf) (§2, Lemmas 1–2, Corollary 3, Lemma 4 and Theorem 5: correctness for even $r$, $s \mid r$ and $r \ge 2s^2$).
