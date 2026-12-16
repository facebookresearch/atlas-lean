# Work and cache complexity

Let $Z$ and $L$ be natural numbers with $0 < L \le Z$. For any finite list of [RAM step records](ram-step-accesses.md), the cost is a pair:

- The *work* is the number of records, counting even steps with no data-word accesses.
- The *cache complexity* is the number of misses on the initially empty [ideal cache](the-ideal-cache-model.md) of $Z$ words with lines of $L$ words. Its requests come from concatenating the address lists in step order, retaining repeated reads and writes.

For an empty list both costs are zero. Neither definition requires a [tall cache](tall-cache.md).

For an [algorithm](cache-algorithm.md) on an input of size $n$, apply these measures to its [completed trace](ram-trace.md). The work $W(n)$ is the running time in unit-cost RAM instructions. Write the cache complexity as $Q(n; Z, L)$, or $Q(n)$ when the configuration is understood. These costs are per execution: the notation does not specify how to combine different inputs of the same size.

## Sources

- Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999, pp. 285–297 (§1 and Figure 1)][frigo1999cacheoblivious] (not read; unverified)
- H. Prokop, *Cache-Oblivious Algorithms*, S.M. thesis, Massachusetts Institute of Technology, 1999, MIT DSpace copy, §1, pp. 9–12, Figure 1-1 and assumption (1.1) (not read; unverified)
- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*, ACM Transactions on Algorithms 8(1), Article 4, 2012, [doi:10.1145/2071379.2071383](https://doi.org/10.1145/2071379.2071383), §1, pp. 4:2–4:3 (not read; unverified)

[frigo1999cacheoblivious]: https://www.fftw.org/~athena/papers/FrigoLePr99.ps.gz
