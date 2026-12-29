# The tall-cache assumption

Let $I$ be an index set and $\mathcal F$ a filter on $I$. For each $i \in I$, let an [ideal cache](the-ideal-cache-model.md) have size $Z_i$ and line length $L_i$ in words, with $Z_i,L_i$ natural numbers and $0 < L_i \le Z_i$.

The family is *tall* along $\mathcal F$ if $Z = \Omega(L^2)$, that is, $i \mapsto L_i^2$ is big-O of $i \mapsto Z_i$ along $\mathcal F$, with both functions real-valued. This is a [uniform asymptotic lower bound](tall-cache-iff.md), not a requirement that every cache satisfy $Z_i \ge L_i^2$.

## Sources

- Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999 (§1, assumption (1))][frigo1999cacheoblivious] (not read; unverified)

[frigo1999cacheoblivious]: https://www.fftw.org/~athena/papers/FrigoLePr99.ps.gz
