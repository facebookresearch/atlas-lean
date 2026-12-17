# Exact values of the Chvatal-Sankoff longest common subsequence constants

For two independent uniformly random words of length $n$ over a $\sigma$-letter alphabet, the expected length of a longest common subsequence divided by $n$ converges to the Chvátal–Sankoff constant $\gamma_\sigma$; Heineman, Miller, Reichman, Salls, Sárközy and Soiffer describe determining the exact values of these constants as a well-known open problem.

**Constants.** For $\sigma\ge 2$ let $U,V$ be independent and uniform on $\{1,\dots,\sigma\}^n$ and let $L_n^{(\sigma)}$ be the length of a longest common subsequence of $U$ and $V$. Chvátal and Sankoff prove that $\mathbb{E}[L_n^{(\sigma)}]/n$ converges; its limit $\gamma_\sigma$ is the Chvátal–Sankoff constant for alphabet size $\sigma$. The binary constant $\gamma_2$ is [the binary Chvátal–Sankoff constant](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/binary-chvatal-sankoff-constant.md), and its existence as a limit is [the Chvátal–Sankoff theorem](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/chvatal-sankoff-limit-exists-holds.md). The four-letter case $\gamma_4$ models DNA.

**Question.** Determine the exact value of $\gamma_\sigma$, in particular of $\gamma_2$ and $\gamma_4$.

## What would settle it

A proof that $\gamma_2$ (or $\gamma_4$, or $\gamma_\sigma$ for some $\sigma$) equals an explicitly given real number; or, short of that, upper and lower bounds that provably converge to $\gamma_\sigma$.

## Status

Status (as of 2026-12-12): Open problem as posed by Heineman, Miller, Reichman, Salls, Sárközy and Soiffer (2025, abstract and Section 1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source writes that "these values are known as the Chvátal-Sankoff constants, and determining their exact values is a well-known open problem" (abstract of arXiv:2407.10925v1). Known bounds for $\sigma=2$ include [the Heineman et al. lower bound](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/heineman-lower-bound-wanted.md) $0.792665992\le\gamma_2$ and [Lueker's upper bound](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/lueker-upper-bound-wanted.md) $\gamma_2\le 0.826280$. Kiwi, Loebl and Matoušek prove $\gamma_\sigma\sqrt\sigma\to 2$ as $\sigma\to\infty$.

## Depends on

- [Binary Chvátal–Sankoff constant](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/binary-chvatal-sankoff-constant.md)
- [Chvátal–Sankoff theorem: the binary LCS limit exists](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/chvatal-sankoff-limit-exists-holds.md)

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: "determine the exact value" asks for an unknown real number, so it becomes a proposition only once a candidate closed form is proposed. Planned pages: (1) the Chvátal–Sankoff constant $\gamma_\sigma$ for each alphabet size $\sigma\ge 2$, as the limit of the normalized expected longest-common-subsequence length (extending [the binary Chvátal–Sankoff constant](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/binary-chvatal-sankoff-constant.md) and [the Chvátal–Sankoff theorem](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/chvatal-sankoff-limit-exists-holds.md)); (2) for $\sigma=2$ and $\sigma=4$ separately, the value proposition $\gamma_\sigma=c_\sigma$ for an explicit candidate $c_\sigma$; (3) intermediate propositions such as convergent computable upper and lower bounds.

## Sources

- D. Soiffer, A. Salls, C. Miller, D. Reichman, G. N. Sárközy, G. T. Heineman, "Improved lower bounds on the expected length of longest common subsequences", *2025 IEEE International Symposium on Information Theory (ISIT)* (2025), 1–6. <https://doi.org/10.1109/ISIT63088.2025.11195592>; abstract and Section 1 of arXiv:2407.10925v1. <https://arxiv.org/abs/2407.10925v1>
- V. Chvátal, D. Sankoff, "Longest common subsequences of two random sequences", *Journal of Applied Probability* 12(2) (1975), 306–315. <https://doi.org/10.2307/3212444>
- M. Kiwi, M. Loebl, J. Matoušek, "Expected length of the longest common subsequence for large alphabets", *Advances in Mathematics* 197(2) (2005), 480–498. <https://doi.org/10.1016/j.aim.2004.10.012>
