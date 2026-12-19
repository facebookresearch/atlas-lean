# The height lemma for LCP arrays

Let $w = w_0 w_1 \cdots w_{n-1}$ be a word of length $n$ over a linearly ordered alphabet, with words ordered lexicographically, a proper prefix of a word coming before that word. The [suffix array](../../data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md) of $w$ lists the positions $0, 1, \dots, n-1$ in increasing order of their suffixes $w_i w_{i+1} \cdots w_{n-1}$, and the rank $\mathrm{rk}(i)$ of a position $i < n$ is its index in that list, counted from $0$. The [predecessor height](predecessor-height.md) $h(i)$ of a position $i < n$ with $\mathrm{rk}(i) > 0$ is the length of the [longest common prefix](../../data-structures/tries-and-integer-dictionaries/suffix-array/lcp.md) of the suffix at $i$ and the suffix at the position of rank $\mathrm{rk}(i) - 1$; for every other $i$, $h(i) = 0$.

Then for every $i$ with $i + 1 < n$, $\mathrm{rk}(i) > 0$ and $\mathrm{rk}(i + 1) > 0$,

$$
h(i + 1) \ge \max\bigl(h(i) - 1, 0\bigr),
$$

that is, $h(i + 1) \ge h(i) - 1$ with subtraction truncated at zero.

## Sources

- T. Kasai, G. Lee, H. Arimura, S. Arikawa and K. Park, "Linear-Time Longest-Common-Prefix Computation in Suffix Arrays and Its Applications", Combinatorial Pattern Matching (CPM 2001), LNCS 2089, Springer, 2001.
