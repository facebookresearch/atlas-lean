# Max-statistic permutation p-value for copy-number aberration units

**Setting.** Let $N \ge 1$ be the number of samples (tumours), $M$ the number of ordered probes and $1 \le L \le M$ a window length. For a real $N \times M$ matrix $x = (x_{nm})$ of thresholded copy-number ratios and a start $k \in \{1, \dots, M-L+1\}$, the mean of the $L$ consecutive probes $k, \dots, k+L-1$ over all samples is

$$U_{k,L}(x) = \frac{1}{LN}\sum_{n=1}^N \sum_{l=k}^{k+L-1} x_{nl},$$

and the largest such mean over all windows of length $L$, including windows that cross the boundaries of copy-number aberration units, is $U^{\max}_L(x) = \max_{1 \le k \le M-L+1} U_{k,L}(x)$. Given an observed matrix $X$ and $T \ge 0$ resampled matrices $X^{(1)}, \dots, X^{(T)}$, the adjusted p-value of the window starting at $k$ is

$$P_k = \frac{1 + \#\{\, t \in \{1,\dots,T\} : U_{k,L}(X) \le U^{\max}_L(X^{(t)}) \,\}}{T+1},$$

so that a resampled matrix counts once whenever its largest length-$L$ window mean is at least the observed window mean $U_{k,L}(X)$, ties included, and $P_k = 1$ when $T = 0$.

**Theorem.** Let $\mu$ be a Borel probability measure on $(\mathbb{R}^{N \times M})^{T+1}$, the joint law of $(X^{(1)}, \dots, X^{(T)}, X)$, with the observed matrix in the last coordinate. Suppose $\mu$ is invariant under every relabeling of the $T+1$ matrices, that is, under every permutation of the $T+1$ coordinates. Then for every $\alpha \in [0,1]$,

$$\mu\bigl(\exists\, k \in \{1,\dots,M-L+1\} :\ P_k \le \alpha\bigr) \le \alpha .$$

In particular, when this exchangeability hypothesis (the complete null, under which no window is recurrently aberrant) holds, the probability that some window of length $L$ has adjusted p-value at most $\alpha$ is at most $\alpha$: the adjusted p-values are valid and control the family-wise error rate in the weak sense, over all windows of that length. This includes any data-dependent subset of the windows, such as the observed units of that length. The bound is for one length $L$ and one tail, not a simultaneous adjustment over several lengths or tails.

## Remarks

The source's claims beyond the statement above. It defines the units and the resampling that feed the statement: "A sequence of consecutive CNA probes with no breakpoints is defined as a CNA unit, denoted by $u(k, L)$ with $k$ being the starting probe index and $L$ being the length of the CNA unit" (Definition 2), and "in each permutation, we randomly place the already-defined CNA units over the whole genome or each chromosome within each sample" (the discussion after Algorithm 1, step (3)); neither the segmentation into units nor the sampling of the resampled matrices is part of the theorem above, which assumes only the exchangeability of the matrices. For deletions, "the empirical P-values on $X^{\mathrm{deletion}}$ are calculated by the extreme left-hand tail probabilities and reversing the inequality in Eq. (4)" (after Eq. (4)); the left-tail form is [Max Window PValue neg](../max-window-pvalue-neg.md). The source also states that the "max" operation "automatically adjusted P-values for multiple comparisons across CNA units thus controls the family-wise error rate" (after Eq. (4)), citing earlier work rather than proving it, and does not state the exchangeability hypothesis. The theorem above proves the bound under that hypothesis; it is not asserted for the source's permutation scheme.

## Expansion

Comparing every unit with the maximum score over the whole permuted genome is the max-$T$ device: a family-wise error occurs only if the observed maximum ranks among the top $\lfloor u(T+1)\rfloor$ of $T+1$ exchangeable maxima, which has probability at most $u$; the $+1$ in numerator and denominator makes the Monte Carlo p-value exact rather than anti-conservative. Permuting whole units preserves the correlation between adjacent probes that per-probe permutation, as in the [GISTIC permutation null](../../gistic-permutation-null-for-copy-number-scores/permutation-null.md), destroys, and computing the null separately for each length $L$ accounts for the length dependence of background aberration rates.

## Sources

- X. Yuan, G. Yu, X. Hou, I.-M. Shih, R. Clarke, J. Zhang, E. P. Hoffman, R. R. Wang, Z. Zhang and Y. Wang, "Genome-wide identification of significant aberrations in cancer genome", BMC Genomics 13 (2012), 342, <https://doi.org/10.1186/1471-2164-13-342>, PMCID PMC3428679. Definitions 1 and 2, Eqs. (1)–(4) and Algorithm 1.
