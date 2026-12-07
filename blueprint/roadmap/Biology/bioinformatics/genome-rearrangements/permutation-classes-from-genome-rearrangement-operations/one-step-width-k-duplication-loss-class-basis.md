# One-step width-K duplication-loss class basis

This page is about the bounded-width variant of the tandem duplication–random loss model, in which only windows of at most $K$ genes may be duplicated. It describes, by forbidden patterns, which permutations can be reached from the sorted order in a single step.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the bounded-width variant a step costs $1$ if $w\le K$ and $\infty$ otherwise, for a parameter $K\ge2$ (a step of width $1$ never changes the genome). Let $\mathcal C(K,p)$ be the set of permutations (of any length) obtainable from the identity in at most $p$ steps of width at most $K$.

**Patterns.** A permutation $\pi\in S_k$ is a *pattern* of $\sigma$ if some $k$ entries of $\sigma$, read from left to right, are in the same relative order as $\pi_1\cdots\pi_k$; otherwise $\sigma$ *avoids* $\pi$. The class of permutations avoiding a set of patterns is the set of all permutations, of any size, that avoid each of them. Here $321$, $3142$ and $2143$ are permutations written as words. A *descent* of $\sigma\in S_n$ is a position $i$ with $1\le i\le n-1$ and $\sigma_i>\sigma_{i+1}$. A permutation of $S_{K+1}$ *starts with* $1$ when its first entry is $1$, and *ends with* $K+1$ when its last entry is $K+1$.

**Theorem.** For finite $K\ge2$, $\mathcal C(K,1)$ is the class of permutations avoiding the $3+2^{K-1}$ patterns $\{321,3142,2143\}\cup D$, where $D$ is the set of permutations of $S_{K+1}$ with exactly one descent that neither start with $1$ nor end with $K+1$.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 2.2, Theorem. <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
