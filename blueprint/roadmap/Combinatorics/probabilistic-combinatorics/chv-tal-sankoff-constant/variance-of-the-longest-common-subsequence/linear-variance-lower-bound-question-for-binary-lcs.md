# Linear variance lower-bound question for binary LCS

Let $X$ and $Y$ be independent uniform words in $\{0,1\}^n$, and let $L_n=\mathrm{LCS}(X,Y)$ be the length of a longest common subsequence. Does there exist a constant $K>0$, independent of $n$, such that for every integer $n\ge1$,

$$
\mathrm{Var}(L_n)\ge K n\,?
$$

## Depends on

- [The finite set of pairs of binary strings](../uniform-binary-string-pairs.md), with the uniform probability law.
- [Length of a longest common subsequence](../lcs-length.md)

## Status

Houdré and Işlak (*Electron. J. Probab.* 28 (2023), §1) report the lower-bound order as unknown for independent uniform Bernoulli letters and distinguish that setting from strongly biased cases with matching lower bounds. They also record that contradictory conjectures on the order of this variance have appeared in the literature: a sub-linear one, of order $o(n^{2/3})$, by Chvátal and Sankoff, and a linear one by Waterman. This is the question recorded by that source, not a certification of its current status.

## Sources

- Christian Houdré and Ümit Işlak, “A Central Limit Theorem for the Length of the Longest Common Subsequences in Random Words”, *Electron. J. Probab.* 28 (2023), 1–24, <https://doi.org/10.1214/22-EJP894>; author copy [arXiv:1408.1559v6](https://arxiv.org/abs/1408.1559v6), §1, discussion around equation (1.4) and after Theorem 1.1.
