# Whole-genome duplication-loss distance formula

This page is about the whole-genome duplication–random loss model of genome rearrangement. It asks how many steps are needed to obtain a given gene order from the sorted order, expressed through a simple statistic of the permutation.

**Model.** A genome is a permutation of $1,\dots,n$, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. $S_n$ is the set of these permutations, and the identity is $12\cdots n$. A *tandem duplication–random loss* (duplication-loss) step of width $w$ copies a window of $w$ consecutive genes immediately after itself and then deletes one copy of each duplicated gene, so the window is rearranged into a subsequence of its doubled copy followed by the complementary subsequence. In the whole-genome case $K=\infty$, every step costs $1$ whatever its width, so a step may be taken to act on the whole genome. A permutation *needs* $m$ steps when $m$ is the least number of steps of a scenario that transforms the identity into it. A *descent* of $\sigma$ is a position $i$ with $1\le i\le n-1$ and $\sigma_i>\sigma_{i+1}$, and $\mathrm{desc}(\sigma)$ is the number of descents of $\sigma$. $\log_2$ is the logarithm to base $2$, and $\lceil x\rceil$ is the least integer that is at least $x$.

**Theorem.** With $K=\infty$ (whole-genome duplication–random loss), a permutation $\sigma\in S_n$ needs exactly

$$\left\lceil \log_2\big(\mathrm{desc}(\sigma)+1\big)\right\rceil$$

steps, where $\mathrm{desc}(\sigma)$ is the number of descents.

## Expansion

A whole-genome step outputs a subsequence of the genome followed by the complementary subsequence, each order-preserving; if the input has $d$ descents the output has at most $2d+1$, so $p$ steps from the identity give at most $2^p-1$ descents, and a merging argument shows this is attained, giving the logarithmic formula.

## Sources

- Mathilde Bouvel, Dominique Rossin, "A variant of the tandem duplication - random loss model of genome rearrangement", arXiv:0801.2524v1 (2008): Section 2.1, first theorem (recalled there from Chaudhuri, Chen, Mihaescu and Rao). <https://arxiv.org/abs/0801.2524v1> Published version: Theoretical Computer Science 410, 8-10 (2009), <https://doi.org/10.1016/j.tcs.2008.11.017>.
