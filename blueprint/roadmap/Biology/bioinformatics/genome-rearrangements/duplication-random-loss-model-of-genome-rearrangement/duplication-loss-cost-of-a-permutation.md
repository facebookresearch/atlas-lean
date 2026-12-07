# Duplication-loss cost of a permutation

This page concerns the whole-genome duplication–random loss model of genome rearrangement, in which a genome is a permutation of its genes. It asks how many whole-genome duplication–loss steps are needed to turn the identity into a given permutation, and which permutations can be reached in a given number of steps.

**Model.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ denotes the set of all permutations of size $n$. The identity $12\cdots n$ is the permutation with $\sigma_i = i$ for every $i$. A genome of $n$ genes is a permutation $\sigma \in S_n$. A *duplication–loss step* duplicates a fragment of consecutive genes, inserting the copy immediately after the original (tandem duplication), and then deletes one copy of every duplicated gene (random loss). In the *whole-genome duplication–random loss* model the duplicated fragment is the whole genome. An increasing substring of $\sigma$ is a sequence of consecutive entries of $\sigma$ in increasing order. It is maximal if it can be extended neither on the left nor on the right. $r(\sigma)$ is the number of maximal increasing substrings of $\sigma$. A descent of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$. For a real number $x$, $\lceil x\rceil$ is the smallest integer at least $x$, and $\log_2$ is the logarithm to base 2. $p$ is a non-negative integer.

**Theorem.** Let $\sigma \in S_n$. Exactly $\lceil \log_2 r(\sigma)\rceil$ whole-genome duplication–loss steps are necessary and sufficient to obtain $\sigma$ from the identity $12\cdots n$, where $r(\sigma)$ is the number of maximal increasing substrings of $\sigma$. Consequently, the permutations obtainable in at most $p$ steps are exactly those with at most $2^p - 1$ descents.

## Expansion

One whole-genome duplication–loss step interleaves two increasing subsequences, so it can at most double the number of increasing runs, which gives the $\lceil\log_2 r\rceil$ cost and the descent bound $2^p - 1$.

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 1.2 (Theorems 1 and 2), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
