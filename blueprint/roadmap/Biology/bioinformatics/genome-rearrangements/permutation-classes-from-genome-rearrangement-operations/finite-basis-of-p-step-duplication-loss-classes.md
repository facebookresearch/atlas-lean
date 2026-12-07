# Finite basis of p-step duplication-loss classes

This page is about the bounded-width variant of the tandem duplication–random loss model. It asks whether the permutations reachable from the sorted order in a fixed number $p$ of steps of width at most $K$ are described by finitely many forbidden patterns, and how large those patterns can be.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, $n$ is the *size* of a permutation of $S_n$, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the bounded-width variant a step costs $1$ if $w\le K$ and $\infty$ otherwise, for a parameter $K\ge2$. For an integer $p\ge0$, let $\mathcal C(K,p)$ be the set of permutations (of any length) obtainable from the identity in at most $p$ steps of width at most $K$.

**Patterns.** A permutation $\pi\in S_k$ is a *pattern* of $\sigma$ if some $k$ entries of $\sigma$, read from left to right, are in the same relative order as $\pi_1\cdots\pi_k$; otherwise $\sigma$ *avoids* $\pi$. A set of permutations is a *pattern-avoiding class* with *basis* $B$ when it is the set of all permutations, of any size, that avoid every element of $B$.

**Theorem.** For all $K,p$ (with $K\ge2$ finite), $\mathcal C(K,p)$ is a pattern-avoiding class with a finite basis, all of whose patterns have size at most $(Kp+2)^2-2$.

## Expansion

Pattern closure holds because deleting entries from the result of a scenario leaves the result of a scenario of the same length on the pattern. For $p$ steps of width at most $K$, a basis element has a value-position domain (entries not at their own position, together with the positions they cross) of size at most $2Kp+2$; a longer basis element would contain a sorted block of $Kp+1$ fixed points that a scenario can avoid touching, contradicting minimality, which yields the $(Kp+2)^2-2$ bound. Duplication-loss steps are not reversible, so $\mathcal C(K,p)$ is not the class of permutations sortable in $p$ steps.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 2.3, Theorem. <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
