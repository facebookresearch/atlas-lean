# Max-statistic permutation p-value for copy-number aberration units

**Setting.** Let $N \ge 1$ be the number of samples (tumours), $M$ the number of ordered probes and $1 \le L \le M$ a window length. For a real $N \times M$ matrix $x = (x_{nm})$ of thresholded copy-number ratios and a start $k \in \{1, \dots, M-L+1\}$, the mean of the $L$ consecutive probes $k, \dots, k+L-1$ over all samples is

$$U_{k,L}(x) = \frac{1}{LN}\sum_{n=1}^N \sum_{l=k}^{k+L-1} x_{nl},$$

and the largest such mean over all windows of length $L$, including windows that cross the boundaries of copy-number aberration units, is $U^{\max}_L(x) = \max_{1 \le k \le M-L+1} U_{k,L}(x)$. Given an observed matrix $X$ and $T \ge 0$ resampled matrices $X^{(1)}, \dots, X^{(T)}$, the adjusted p-value of the window starting at $k$ is

$$P_k = \frac{1 + \#\{\, t \in \{1,\dots,T\} : U_{k,L}(X) \le U^{\max}_L(X^{(t)}) \,\}}{T+1},$$

so that a resampled matrix counts once whenever its largest length-$L$ window mean is at least the observed window mean $U_{k,L}(X)$, ties included, and $P_k = 1$ when $T = 0$.

**Theorem.** Let $\mu$ be a Borel probability measure on $(\mathbb{R}^{N \times M})^{T+1}$, the joint law of $(X^{(1)}, \dots, X^{(T)}, X)$, with the observed matrix in the last coordinate. Suppose $\mu$ is invariant under every relabeling of the $T+1$ matrices, that is, under every permutation of the $T+1$ coordinates. Then for every $\alpha \in [0,1]$,

$$\mu\bigl(\exists\, k \in \{1,\dots,M-L+1\} :\ P_k \le \alpha\bigr) \le \alpha .$$

In particular, when the matrices are exchangeable under the complete null, under which no window is recurrently aberrant, the probability that some window of length $L$ has adjusted p-value at most $\alpha$ is at most $\alpha$: the adjusted p-values are valid and control the family-wise error rate in the weak sense, over all windows of that length. This includes any data-dependent subset of the windows, such as the observed units of that length. The bound is for one length $L$ and one tail, not a simultaneous adjustment over several lengths or tails.

## Remarks

Yuan et al. (Definition 2; Algorithm 1, step (3); discussion of Eq. (4)) take a unit to be consecutive probes without a breakpoint. They relocate units within each sample, genome-wide or chromosome by chromosome, and reverse the tail for deletions; see [the left-tail identity](../max-window-pvalue-neg.md). They cite earlier work for family-wise control by the maximum without stating exchangeability. The theorem here assumes exchangeability and does not establish it for this scheme.

## Expansion

Comparing every unit with the maximum score over the whole permuted genome is the max-$T$ device: a family-wise error occurs only if the observed maximum ranks among the top $\lfloor u(T+1)\rfloor$ of $T+1$ exchangeable maxima, which has probability at most $u$; the $+1$ in numerator and denominator makes the Monte Carlo p-value exact rather than anti-conservative. Permuting whole units preserves the correlation between adjacent probes that per-probe permutation, as in the [GISTIC permutation null](../../gistic-permutation-null-for-copy-number-scores/permutation-null.md), destroys, and computing the null separately for each length $L$ accounts for the length dependence of background aberration rates.

## Sources

- X. Yuan, G. Yu, X. Hou, I.-M. Shih, R. Clarke, J. Zhang, E. P. Hoffman, R. R. Wang, Z. Zhang and Y. Wang, "Genome-wide identification of significant aberrations in cancer genome", BMC Genomics 13 (2012), 342, <https://doi.org/10.1186/1471-2164-13-342>, PMCID PMC3428679. Definitions 1 and 2, Eqs. (1)–(4) and Algorithm 1.
