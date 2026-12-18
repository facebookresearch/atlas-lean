# Sampling residues by reducing uniform bit strings

Let $m \ge 1$ and $k \ge 0$ be natural numbers, and let $N = 2^k$. Let $p_k$ be the law of $x \bmod m$, where $x$ is uniform on $\{0, \dots, N - 1\}$, the integer encoded by $k$ fair bits. Represent the residues modulo $m$ by $\{0, \dots, m - 1\}$, every subset of which is measurable, and let $U$ be the uniform law on this set. Write $N = am + r$ with $a = \lfloor N/m \rfloor$ and $0 \le r < m$. Then:

1. each residue $j \in \{0, \dots, m - 1\}$ has $p_k$-mass $(a + 1)/N$ if $j < r$ and $a/N$ otherwise, hence at least $\lfloor N/m \rfloor / N$;
2. the [total variation distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) between $p_k$ and $U$, taken as probability measures, is $d_{TV}(p_k, U) = r(m - r)/(mN)$, and $d_{TV}(p_k, U) \le m/N$;
3. for every natural number $n$, the bit length $k = \lceil \log_2 m \rceil + n$, where $\lceil \log_2 m \rceil$ is the least natural number $c$ with $m \le 2^c$, gives $d_{TV}(p_k, U) \le 2^{-n}$, and so $d_{TV}(p_k, U) \le 2^{1-n}$.

Taking $m = q$ gives the bound $2^{-n}$ when exponents modulo a group order $q$ are sampled from fair coins. The bit length $k = 0$ is included, with the single input integer $0$, and so is the case $N < m$. When $m$ divides $N$, as for $m = 1$ or for a power of two $m \le N$, $r = 0$ and the distance is $0$.

## Remarks

The source's claims beyond the statement above. For $N \ge m$, Boneh and Shoup obtain the bound in the strict form $d_{TV}(p_k, U) < m/N$, by comparing $x \bmod m$ with the reduction of a uniform integer below $\lceil N/m \rceil m$, whose residue is exactly uniform (D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, §3.11, Example 3.2, p. 86).

## Sources

- D. Boneh and V. Shoup, [*A Graduate Course in Applied Cryptography*](https://toc.cryptobook.us/book.pdf), draft textbook, version 0.6, January 2023: §3.11, Example 3.2, p. 86, for the bound $m/N$ when $N \ge m$; Remark 23.5, p. 1059, for sampling a residue modulo $q$ by reducing $k$ uniform bits, at distance below $q/2^k$ from uniform. The exact masses, the exact distance, the case $N < m$ and the choice $k = \lceil \log_2 m \rceil + n$ are derived here, by counting the inputs in each residue class.
- D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, 3rd edition, Addison-Wesley, 1997 (not read; unverified).
