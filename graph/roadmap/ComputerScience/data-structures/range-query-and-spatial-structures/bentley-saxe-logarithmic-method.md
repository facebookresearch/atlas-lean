# Bentley–Saxe: the logarithmic method for decomposable searching problems

Bentley and Saxe showed that any static data structure for a decomposable searching problem becomes an insertion-supporting dynamic structure by keeping blocks of sizes powers of two, like a binary counter, losing at most a logarithmic factor in query time and amortized insertion time.

**Theorem (Bentley–Saxe, 1980).** A searching problem assigns to each query $x$ and finite set $S$ an answer $Q(x, S)$ in a set with a binary operation $\square$; it is *decomposable* if $Q(x, A \cup B) = Q(x, A) \,\square\, Q(x, B)$ for all disjoint finite $A, B$, and $\square$ is computable in $O(1)$ time; the answer $Q(x, \emptyset)$ for the empty set is assumed computable in $O(1)$ time. Suppose a static structure for a set of $n \ge 1$ elements can be built in time $P(n)$, uses space $\mathrm{Sp}(n)$ and answers a query in time $T(n)$, where $P(n) \ge n$ and $P(n)/n$ and $T(n)$ are nondecreasing. Then the *logarithmic method* gives a structure that starts empty and supports insertions of distinct elements and queries as follows, with $n \ge 0$ the current number of elements:

- writing $n = \sum_{i \in I} 2^i$ in binary, the structure consists of one static structure, retaining the elements for rebuilding, on exactly $2^i$ elements for each $i \in I$ (no structure when $n = 0$), so it has at most $\lceil \log_2(n + 1) \rceil$ blocks;
- any sequence of $N \ge 1$ insertions into the initially empty structure takes total time $O\bigl(P(N) \log_2(N + 1)\bigr)$, that is, $O\bigl(\tfrac{P(N)}{N} \log_2(N + 1)\bigr)$ amortized time per insertion;
- a query takes time $O\bigl(1 + \sum_{i \in I} T(2^i)\bigr)$, hence $O\bigl(T(n) \log_2(n + 1)\bigr)$ for $n \ge 1$; if moreover $T(x)/x^{\varepsilon}$ is nondecreasing for some constant $\varepsilon \gt 0$, then $T(2^i) \le T(n)\,(2^i/n)^{\varepsilon}$ for $2^i \le n$ and the sum is at most $T(n)/(1 - 2^{-\varepsilon})$, so the query time is $O(T(n))$;
- counting the stored elements in $\mathrm{Sp}$, the space is $O(\log_2(n + 1)) + \sum_{i \in I} \mathrm{Sp}(2^i)$; if $\mathrm{Sp}(x)/x$ is nondecreasing, then $\mathrm{Sp}(2^i) \le (2^i/n)\,\mathrm{Sp}(n)$ and the space is at most $\mathrm{Sp}(n) + O(\log_2(n + 1))$.

Without a growth condition of this kind the sum of the block query times need not be $O(T(n))$: a nondecreasing $T$ that is constant on a long range of block sizes makes all blocks in that range equally expensive.

## Expansion

An insertion behaves like a binary counter increment: if the lowest $j$ bits of $n$ are set, it collects the elements of the blocks of sizes $2^0, \dots, 2^{j-1}$ together with the new element and builds one static structure on these $2^j$ elements, discarding the old blocks. Each element participates in at most $\lceil \log_2(N + 1) \rceil$ rebuilds during $N$ insertions, and a rebuild of size $2^i$ costs $P(2^i) \le 2^i P(N)/N$ because $P(x)/x$ is nondecreasing, which gives the insertion bound. A query is answered in each block and the answers are combined with $\square$, which is correct by decomposability; the stated bounds follow by summing over the blocks.

Key unstated prerequisites needed before this node is ready for formalization:

- Decomposable searching problems and the combination of block answers by $\square$.
- The binary-counter amortization of rebuilds and the bound $P(2^i) \le 2^i P(N)/N$ from monotonicity of $P(x)/x$.
- Geometric sums of block query times and block spaces under the growth conditions above.

## Depends on

None.

## Proof depends on

- [Bin Counter Amortized](../amortized-persistent-and-concurrent-structures/amortized-analysis/bin-counter-amortized.md)

## Sources

- J. L. Bentley and J. B. Saxe, “Decomposable searching problems I. Static-to-dynamic transformation”, *Journal of Algorithms* 1(4) (1980), 301–358, [doi:10.1016/0196-6774(80)90015-2](https://doi.org/10.1016/0196-6774(80)90015-2) (the logarithmic method, the main static-to-dynamic transformation for insertions).
