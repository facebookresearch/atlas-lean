# Linear variance lower-bound question for binary LCS

Let $X$ and $Y$ be independent uniform words in $\{0,1\}^n$, and let $L_n=\mathrm{LCS}(X,Y)$ be the length of a longest common subsequence. Do there exist $c>0$ and an integer $n_0\ge1$ such that for every integer $n\ge n_0$,

$$
\mathrm{Var}(L_n)\ge c n\,?
$$

Together with the [linear upper bound](linear-variance-upper-bound-for-binary-lcs.md), an affirmative answer would determine the order of growth of the variance. Bounds in biased letter models do not answer this question about uniform words.

## Depends on

- [The finite set of pairs of binary strings](../uniform-binary-string-pairs.md), with the uniform probability law.
- [Length of a longest common subsequence](../lcs-length.md)

## Status

Houdré and Işlak ([arXiv:1408.1559v6](https://arxiv.org/abs/1408.1559v6), January 2023, §1) report the lower-bound order as unknown for independent uniform Bernoulli letters and distinguish that setting from strongly biased cases with matching lower bounds. This is the question recorded by that source, not a certification of its current status.

## Sources

- Christian Houdré and Ümit Işlak, “A Central Limit Theorem for the Length of the Longest Common Subsequences in Random Words”, [arXiv:1408.1559v6](https://arxiv.org/abs/1408.1559v6) (2023), §1, discussion around equation (1.4) and after Theorem 1.1.
