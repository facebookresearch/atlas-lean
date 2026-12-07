# Catalan count of minimal permutations of size 2d

This page counts the minimal permutations with d descents that have size 2d, the largest size such permutations can have.

**Setting.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. A descent of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$. $\pi$ is a pattern of $\sigma$ ($\pi \prec \sigma$) if some subsequence of $\sigma$ is order-isomorphic to $\pi$. A permutation $\sigma$ is *minimal with $d$ descents* if it has $d$ descents and no pattern $\pi \prec \sigma$ with $\pi \ne \sigma$ has $d$ descents. $\binom{2d}{d}$ is the binomial coefficient $\frac{(2d)!}{d!\,d!}$.

**Theorem.** Let $d \ge 1$. Minimal permutations with $d$ descents of size $2d$ are counted by the Catalan number $C_d = \frac{1}{d+1}\binom{2d}{d}$.

## Expansion

At the maximal size $2d$ ascents and descents alternate, and the order constraints form a ladder poset whose linear extensions biject with Dyck paths of length $2d$.

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 3 (Theorem 5), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
