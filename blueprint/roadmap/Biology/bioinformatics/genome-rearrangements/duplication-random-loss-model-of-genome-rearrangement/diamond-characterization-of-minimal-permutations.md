# Diamond characterization of minimal permutations

Minimal permutations with d descents are the excluded patterns of the classes that arise in the whole-genome duplication–random loss model. Their definition by pattern involvement is hard to test. This page asks for a local condition on the entries around each ascent that decides minimality, and what it implies for their shape and size.

**Setting.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. A descent (resp. ascent) of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$ (resp. $\sigma_i < \sigma_{i+1}$). The pair $\sigma_i\sigma_{i+1}$ at an ascent is also called an ascent. An ascent at position $i$ is surrounded by descents if positions $i-1$ and $i+1$ are descents. $\pi$ is a pattern of $\sigma$ ($\pi \prec \sigma$) if some subsequence $\sigma_{i_1}\cdots\sigma_{i_k}$ of $\sigma$, with $i_1 < \dots < i_k$, is order-isomorphic to $\pi$, that is, $\sigma_{i_\ell} < \sigma_{i_m}$ exactly when $\pi_\ell < \pi_m$. Such a subsequence is an occurrence of $\pi$. $2143$ and $3142$ are the permutations of size 4 written as these words. A permutation $\sigma$ is *minimal with $d$ descents* if it has $d$ descents and no pattern $\pi \prec \sigma$ with $\pi \ne \sigma$ has $d$ descents.

**Theorem.** Let $d\ge1$. A permutation $\sigma$ of size $n$ is minimal with $d$ descents if and only if it has exactly $d$ descents and every ascent $\sigma_i\sigma_{i+1}$ satisfies $2 \le i \le n-2$ with $\sigma_{i-1}\sigma_i\sigma_{i+1}\sigma_{i+2}$ an occurrence of $2143$ or $3142$. In particular every ascent is surrounded by descents and $d+1 \le n \le 2d$.

## Expansion

Minimality means that deleting any element destroys a descent; an ascent $\sigma_i < \sigma_{i+1}$ flanked by descents survives this test exactly when the four entries around it form $2143$ or $3142$.

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 2 (Theorem 4 and Proposition 2), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
