# Number of minimal permutations of size d+2

This page counts the minimal permutations with d descents that have size d+2, the smallest size after d+1 at which such permutations exist.

**Setting.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. A descent (resp. ascent) of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$ (resp. $\sigma_i < \sigma_{i+1}$). $\pi$ is a pattern of $\sigma$ ($\pi \prec \sigma$) if some subsequence of $\sigma$ is order-isomorphic to $\pi$. A permutation $\sigma$ is *minimal with $d$ descents* if it has $d$ descents and no pattern $\pi \prec \sigma$ with $\pi \ne \sigma$ has $d$ descents.

**Theorem.** Let $d \ge 1$. Minimal permutations with $d$ descents of size $d+2$ are counted by $s_d = 2^{d+2} - (d+1)(d+2) - 2$.

## Expansion

At size $d+2$ there is exactly one ascent (a permutation of size $n$ with $d$ descents has $n-1-d$ ascents).

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 4 (Theorem 6), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
