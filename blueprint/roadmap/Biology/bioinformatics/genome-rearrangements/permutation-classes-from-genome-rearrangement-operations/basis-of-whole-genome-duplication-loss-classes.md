# Basis of whole-genome duplication-loss classes

This page is about the whole-genome duplication–random loss model of genome rearrangement. It asks which permutations can be reached from the sorted order in a bounded number of steps, and describes that set through forbidden patterns.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, $n$ is the *size* of a permutation of $S_n$, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the whole-genome case $K=\infty$, every step costs $1$ whatever its width. For an integer $p\ge0$, a permutation of size $n$ is *obtainable in at most $p$ steps* when some scenario of at most $p$ steps transforms $12\cdots n$ into it.

**Patterns.** A permutation $\pi\in S_k$ is a *pattern* of $\sigma$ if some $k$ entries of $\sigma$, read from left to right, are in the same relative order as $\pi_1\cdots\pi_k$; otherwise $\sigma$ *avoids* $\pi$. A set of permutations is a *pattern-avoiding class* with *basis* $B$ when it is the set of all permutations, of any size, that avoid every element of $B$. A *descent* of $\sigma$ is a position $i$ with $1\le i\le n-1$ and $\sigma_i>\sigma_{i+1}$. A permutation is *pattern-minimal* with exactly $2^p$ descents when it has exactly $2^p$ descents and no pattern of it other than itself has $2^p$ descents.

**Theorem.** With $K=\infty$ (whole-genome duplication–random loss), the permutations obtainable in at most $p$ steps form a pattern-avoiding class whose (finite) basis is the set of pattern-minimal permutations with exactly $2^p$ descents.

## Expansion

Pattern closure holds because deleting entries from the result of a scenario leaves the result of a scenario of the same length on the pattern.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 2.1, second theorem. <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
