# Cycle base graph of combinatory maps

Let $m = 2 \lfloor n/2 \rfloor$, which is $n$ for
even $n$ and $n - 1$ for odd $n$, and let $\sigma$ be an injection of $\{0, \dots, m - 1\}$ into
the positions. The base graph $\mathcal H = C_m(\sigma)$ is the graph on the positions with the
edges $\{\sigma(i), \sigma(i + 1)\}$, the index $i + 1$ read modulo $m$. For even $n$, $\sigma$ is
a permutation $\sigma_n$ of the positions and $\mathcal H = C_n(\sigma_n)$; for odd $n$, $\sigma$
is a bijection $\sigma_{n-1}$ onto the positions other than one position $u$, and
$\mathcal H = C_{n-1}(\sigma_{n-1}) \cup \{u\}$ leaves $u$ isolated. The edge formula gives a single
edge for $m = 2$ and no edge for $m = 0$.

## Sources

- E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*, arXiv:0706.0760v2 (2007), Section 2, equation (2.5).
