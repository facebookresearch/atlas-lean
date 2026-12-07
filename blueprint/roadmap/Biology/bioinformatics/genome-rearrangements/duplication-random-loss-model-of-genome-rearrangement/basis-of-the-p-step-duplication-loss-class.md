# Basis of the p-step duplication-loss class

In the whole-genome duplication–random loss model, consider the permutations that can be reached from the identity in at most p steps. This page asks whether this set can be described by forbidden patterns, and which patterns those are.

**Model.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. The identity is the permutation $12\cdots n$. A *duplication–loss step* duplicates a fragment of consecutive genes, inserting the copy immediately after the original (tandem duplication), and then deletes one copy of every duplicated gene (random loss). In the *whole-genome duplication–random loss* model the duplicated fragment is the whole genome. $p$ is a non-negative integer. A descent of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$. $\pi$ is a pattern of $\sigma$ ($\pi \prec \sigma$) if some subsequence of $\sigma$ is order-isomorphic to $\pi$, that is, there are positions $i_1 < \dots < i_k$ with $\sigma_{i_\ell} < \sigma_{i_m}$ exactly when $\pi_\ell < \pi_m$. A set of permutations is a *pattern-avoiding class with basis* $\mathcal{B}$ if it consists of exactly the permutations that have no element of $\mathcal{B}$ as a pattern. A permutation with $d$ descents is *minimal for* $\prec$ if no pattern $\pi \prec \sigma$ with $\pi \ne \sigma$ has $d$ descents. $\mathcal{B}_d$ is the set of permutations with $d$ descents that are minimal for $\prec$.

**Theorem.** Consider the permutations obtainable from the identity in at most $p$ whole-genome duplication–loss steps. This set is a pattern-avoiding class with finite basis $\mathcal{B}_d$, $d = 2^p$: the permutations with $d$ descents that are minimal for $\prec$.

## Expansion

Having at most $d - 1$ descents is preserved under taking patterns, so the class is defined by avoiding its minimal non-members, the minimal permutations with $d$ descents.

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 1.3 (Theorem 3), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
