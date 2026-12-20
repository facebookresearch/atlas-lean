# Cache-aware and cache-oblivious algorithms

In the [ideal-cache model](the-ideal-cache-model.md), a RAM algorithm has one of two forms. A program is a finite list of [RAM instructions](../../../TheoryOfComputation/equivalence-of-models/random-access-machines/raminstr.md).

- A *cache-aware* algorithm supplies a function that selects a program for each cache size $Z$ and line length $L$ in words, where $0 < L \le Z$ are natural numbers. This models parameters tunable at compile time or run time to reduce [cache complexity](execution-costs.md). Selection receives no input words. It need not be optimal or even select different programs for different caches.
- A *cache-oblivious* algorithm supplies a single program, with no cache parameters. On a given input it reads and writes the same words in the same order on every such cache: [its trace is independent of the configuration](trace-oblivious.md).

## Sources

- Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999 (§1)][frigo1999cacheoblivious] (not read; unverified)

[frigo1999cacheoblivious]: https://www.fftw.org/~athena/papers/FrigoLePr99.ps.gz
