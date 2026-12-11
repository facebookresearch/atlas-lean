# The phylogenetic Shapley value equals the Fair Proportion index

Let $T^r$ be a rooted phylogenetic tree with leaf set $X$, $|X|=n$, and nonnegative edge lengths $\lambda_e\ge 0$. The **Fair Proportion index** of a taxon $a$ is

$$FP_{T^r}(a)=\sum_{e}\frac{\lambda_e}{D_e},$$

the sum over the edges $e$ on the path from $a$ to the root, where $D_e$ is the number of leaves below $e$. Then for every taxon $a$ the original Shapley value of the rooted phylogenetic-diversity game equals it:

$$SV_{T^r}(a)=FP_{T^r}(a),$$

where $SV_{T^r}(a)=\frac1{n!}\sum_{S\ni a}(|S|-1)!\,(n-|S|)!\,\bigl(PD^r(S)-PD^r(S\setminus\{a\})\bigr)$ and $PD^r(S)$ is the total length of the smallest subtree containing $S$ and the root.

## Sources

- M. Fuchs, E. Y. Jin, "Equality of Shapley value and fair proportion index in phylogenetic trees", Journal of Mathematical Biology 71 (2015), 1133–1147.
- Kristina Wicke, Mareike Fischer, "Comparing the rankings obtained from two biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of Theoretical Biology 430 (2017), 207–214, <https://doi.org/10.1016/j.jtbi.2017.07.010>; numbering as in arXiv:1507.08620v4 (2017), <https://arxiv.org/abs/1507.08620v4>: Definitions 2 and 3 and Theorem 1.
