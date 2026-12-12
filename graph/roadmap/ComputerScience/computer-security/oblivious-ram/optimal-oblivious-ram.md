# OptORAMa: optimal oblivious RAM

Asharov, Komargodski, Lin, Nayak, Peserico and Shi constructed an oblivious RAM with $O(\log N)$ amortized overhead and constant client memory, matching the logarithmic lower bound.

**Theorem (Asharov–Komargodski–Lin–Nayak–Peserico–Shi, 2020).** Assume one-way functions exist. There is an oblivious RAM compiler that simulates any RAM program accessing a memory of $N$ words of $w = \Omega(\log N)$ bits with $O(\log N)$ amortized bandwidth and computational overhead per access, using $O(1)$ words of client private memory, such that the physical access pattern is computationally indistinguishable for any two logical access sequences of the same length (with negligible failure probability in a security parameter, under the assumption that the number of accesses is polynomial). By the Larsen–Nielsen lower bound this overhead is optimal.

## Expansion

The construction follows the hierarchical oblivious RAM paradigm with levels of geometrically increasing size, each organized as an oblivious hash table. The key ingredients are a linear-time oblivious tight compaction algorithm, an oblivious hash table that can be built in linear time from already randomly permuted input, and a technique that reuses the randomness left over in each level when merging, so that rebuilding level $i$ costs time linear in its size and the total amortized cost per access is $O(\log N)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Hierarchical oblivious RAM and oblivious hash tables.
- Oblivious tight compaction in linear time.
- Pseudorandom functions for addressing within levels.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)
- [Oblivious RAM lower bound without balls-and-bins restrictions](oblivious-ram-logarithmic-lower-bound.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)
- [Oblivious RAM lower bound without balls-and-bins restrictions](oblivious-ram-logarithmic-lower-bound.md)

## Sources

- G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico and E. Shi, "OptORAMa: Optimal Oblivious RAM", Advances in Cryptology – EUROCRYPT 2020, LNCS 12106, 403–432, [https://doi.org/10.1007/978-3-030-45724-2_14](https://doi.org/10.1007/978-3-030-45724-2_14) (main theorem on optimal oblivious RAM).
