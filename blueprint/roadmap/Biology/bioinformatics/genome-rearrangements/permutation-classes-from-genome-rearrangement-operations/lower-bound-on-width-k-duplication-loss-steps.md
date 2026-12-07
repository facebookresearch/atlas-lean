# Lower bound on width-K duplication-loss steps

This page is about the bounded-width variant of the tandem duplication–random loss model. It asks how many steps of width at most $K$ are at least needed to obtain a permutation of $n$ genes from the sorted order, for the hardest permutation and for a random one.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the bounded-width variant a step costs $1$ if $w\le K$ and $\infty$ otherwise, for a parameter $K\ge2$.

**Counting steps.** For $\sigma\in S_n$, the number of width-$K$ steps needed to obtain $\sigma$ from the identity is the least number of steps of width at most $K$ in a scenario that transforms $12\cdots n$ into $\sigma$. *In the worst case* means the largest of these numbers over all $\sigma\in S_n$, and *on average* means their mean over all $n!$ permutations of $S_n$. A quantity is $\Omega(f(n))$ when it is at least a positive constant times $f(n)$ for all large enough $n$. $\log$ is the logarithm, and its base changes only the constant.

**Theorem.** For finite $K\ge2$, the number of width-$K$ steps needed to obtain a permutation of $S_n$ from the identity is $\Omega\!\big(\log n+n^2/K^2\big)$ in the worst case and on average; $K$ may depend on $n$.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 3, Propositions 22 and 23 (lower bounds in the worst case and on average). <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
