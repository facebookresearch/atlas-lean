# Bucket-sorting upper bound on width-K steps

This page is about the bounded-width variant of the tandem duplication–random loss model. It asks how many steps of width at most $K$ an explicit bucket-sorting scenario uses to obtain a permutation of $n$ genes from the sorted order, for the hardest permutation and for a random one.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the bounded-width variant a step costs $1$ if $w\le K$ and $\infty$ otherwise, for a parameter $K\ge2$. The whole-genome case is the one where every step may act on the whole genome.

**Bucket-sorting scenario.** For $\sigma\in S_n$, cut the positions $1,\dots,n$ from the right into windows of $\lfloor K/2\rfloor$ consecutive positions, where $\lfloor x\rfloor$ is the largest integer that is at most $x$; the leftmost window has at most $K$ positions. The *bucket-sorting scenario* for $\sigma$ first uses steps of width at most $K$ to move, window by window from the right, the values that $\sigma$ puts in each window into that window of the current genome, keeping them in increasing order. It then rearranges each window into its order in $\sigma$ with the whole-genome scenario of Chaudhuri, Chen, Mihaescu and Rao: each value is labelled with the binary index of the maximal increasing run of the window that holds it, and one step is done per binary digit.

**Counting steps.** The number of steps of the scenario *in the worst case* is its largest value over all $\sigma\in S_n$, and *on average* is its mean over all $n!$ permutations of $S_n$. A quantity is $O(f(n))$ when it is at most a constant times $f(n)$ for all large enough $n$. $\log$ is the logarithm, and its base changes only the constant.

**Theorem.** Let $2\le K\le n$, where $K=n$ is the whole-genome case. Counting the steps of width at most $K$ used to obtain a permutation of $S_n$ from the identity, a bucket-sorting scenario achieves $O\!\big(\tfrac nK\log K+\tfrac{n^2}{K^2}\big)$ in the worst case and on average; $K$ may depend on $n$.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 3, Algorithm 2 and Propositions 20 and 21 (upper bounds in the worst case and on average). <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
