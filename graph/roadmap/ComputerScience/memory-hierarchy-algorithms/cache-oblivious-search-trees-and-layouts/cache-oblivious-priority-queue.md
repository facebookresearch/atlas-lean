# Arge–Bender–Demaine–Holland-Minkley–Munro: an optimal cache-oblivious priority queue

Arge, Bender, Demaine, Holland-Minkley and Munro gave a cache-oblivious priority queue supporting insert, delete and delete-min in $O(\frac{1}{B}\max\{1, \log_{M/B}\frac{N}{B}\})$ amortized memory transfers plus an additive constant, under the tall-cache assumption, matching the external-memory optimum, and applied it to graph algorithms.

**Theorem (Arge–Bender–Demaine–Holland-Minkley–Munro, 2007).** Work in the ideal-cache model: a cache of $M$ elements organized in blocks of $B$ elements, a memory of unbounded size, optimal (offline) replacement, and cost equal to the number of block transfers; assume the tall-cache condition $M \ge c B^2$ for a suitable constant $c$. A *cache-oblivious* algorithm is described without reference to $M$ and $B$. For $N \ge 1$ write

$$
\mathrm{sort}(N) = \frac{N}{B} \max\Bigl\{1, \log_{M/B} \frac{N}{B}\Bigr\}.
$$

There is a cache-oblivious priority queue on a totally ordered set of keys, starting empty with an empty cache, such that any sequence of operations $\mathrm{Insert}$, $\mathrm{Delete}$ (of a given key present in the queue) and $\mathrm{DeleteMin}$ in which the queue never holds more than $N$ elements, of length $K$, costs $O\bigl(1 + \tfrac{K}{N}\,\mathrm{sort}(N)\bigr)$ memory transfers, that is, $O\bigl(\frac{1}{B}\max\{1, \log_{M/B}\frac{N}{B}\}\bigr)$ amortized transfers per operation plus an additive constant. Consequently, under the same assumptions, list ranking of a linked list of $N$ elements stored in an array (each element holding the index of its successor, output: the position of each element in the list) and computing an Euler tour of a tree with $N$ vertices given by its edge list can be done cache-obliviously with $O(1 + \mathrm{sort}(N))$ memory transfers.

## Expansion

The structure consists of levels whose sizes grow doubly exponentially, each containing an up-buffer and a sequence of down-buffers of geometrically related sizes; insertions enter at the smallest level and are pushed up to larger levels, and delete-min pulls the smallest elements down from larger levels, by push and pull operations that scan and distribute contiguous arrays (as in funnelsort). The smaller levels stay in cache. A push or pull at a level of size $X$ above $M$ sorts and distributes its elements, and under the tall-cache assumption each of them is charged $O\bigl(\tfrac{1}{B}\max\{1, \log_{M/B}\tfrac{X}{B}\}\bigr)$ transfers for it. Since the level sizes grow doubly exponentially, these logarithms grow geometrically, and the charges of one element sum to $O\bigl(\tfrac{1}{B}\max\{1, \log_{M/B}\tfrac{N}{B}\}\bigr)$. The number of levels alone, $O(\log\log N)$, does not give the cost. The graph applications use time-forward processing with the priority queue.

Key unstated prerequisites needed before this node is ready for formalization:

- The ideal-cache model, cache-oblivious algorithms and the tall-cache assumption $M = \Omega(B^2)$.
- Cache-oblivious distribution and merging as in funnelsort.
- The doubly exponential level structure with up- and down-buffers and its amortized analysis.
- Time-forward processing for list ranking and Euler tours.

## Depends on

- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)
- [Tall-cache assumptions](../cache-oblivious-sorting-and-tall-cache/tall-cache-assumption.md)

## Proof depends on

- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)
- [Tall-cache assumptions](../cache-oblivious-sorting-and-tall-cache/tall-cache-assumption.md)
- [Funnelsort](../cache-oblivious-algorithms/funnelsort.md)

## Sources

- L. Arge, M. A. Bender, E. D. Demaine, B. Holland-Minkley and J. I. Munro, “An Optimal Cache-Oblivious Priority Queue and Its Application to Graph Algorithms”, *SIAM Journal on Computing* 36(6) (2007), 1672–1695, [doi:10.1137/s0097539703428324](https://doi.org/10.1137/s0097539703428324) (main theorem on the priority queue, as stated in the abstract, and the graph applications built on it).
