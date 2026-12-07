# Cache complexity and cache-oblivious algorithms

An algorithm with an input of size $n$ is measured by its *work* $W(n)$, its running time in a RAM model, and by its *cache complexity* $Q(n; Z, L)$, the number of cache misses it incurs as a function of the size $Z$ and the line length $L$ of the $(Z, L)$ [ideal cache](the-ideal-cache-model.md): the miss count of the sequence of addresses of the words it reads or writes, in order. When $Z$ and $L$ are clear from the context, $Q(n; Z, L)$ is written $Q(n)$.

The cache is *tall* if $Z = \Omega(L^2)$: this is the *tall-cache assumption*.

An algorithm is *cache aware* if it contains parameters, set at compile time or at run time, that can be tuned to optimize its cache complexity for a particular cache size and line length. Otherwise it is *cache oblivious*: nothing in it depends on $Z$ or $L$, so on each input it reads and writes the same words in the same order on every $(Z, L)$ ideal cache.

## Remarks

The sources define $W$ and $Q$ as functions of the input size and leave implicit how inputs of the same size are combined.

## Expansion

Statement prerequisites:

- [The ideal-cache model](the-ideal-cache-model.md)

## Sources

- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, "Cache-oblivious algorithms", *Proceedings of the 40th Annual Symposium on Foundations of Computer Science*, 1999, pp. 285–297, Section 1 and Figure 1: the $(Z, L)$ ideal-cache model, the tall-cache assumption (1), work $W(n)$ and cache complexity $Q(n; Z, L)$, and cache-aware and cache-oblivious algorithms
- H. Prokop, "Cache-oblivious algorithms", S.M. thesis, Massachusetts Institute of Technology, 1999, MIT DSpace copy, Section 1 (pp. 9–12), with the tall-cache assumption (1.1) and Figure 1-1
- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, "Cache-oblivious algorithms", *ACM Transactions on Algorithms* 8(1), Article 4, 2012, DOI [10.1145/2071379.2071383](https://doi.org/10.1145/2071379.2071383), the journal version of the FOCS paper
