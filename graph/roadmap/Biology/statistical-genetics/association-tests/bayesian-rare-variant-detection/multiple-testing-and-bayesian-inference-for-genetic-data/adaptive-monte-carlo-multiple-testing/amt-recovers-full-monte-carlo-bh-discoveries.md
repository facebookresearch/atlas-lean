# Adaptive Monte Carlo multiple testing recovers the full Monte Carlo Benjamini–Hochberg discoveries

**Setting.** Fix $m>0$ hypotheses and $n>0$. A *pool* gives each hypothesis $i$ Boolean Monte Carlo indicators $B_{i,1},\dots,B_{i,n}$, with add-one full Monte Carlo (fMC) p-values $P_i^{\mathrm{fMC}}=\frac{1}{n+1}\big(1+\#\{j:B_{i,j}=1\}\big)$. AMT reveals pool $i$ in the order of a uniformly random permutation of its $n$ entries, independently over $i$, in batches: after batch $l$ it has revealed the first $\min\big(n,\sum_{j=1}^{l}\lceil\gamma^{j}\rceil\big)$ entries, where $\gamma>1$, and the number of batches $L\ge1$ satisfies $L\le\lceil\log(n+1)/\log\gamma\rceil+1$ and $\min\big(n,\sum_{j=1}^{L}\lceil\gamma^{j}\rceil\big)=n$. The bounds $(p_i^{\mathrm{lb}},p_i^{\mathrm{ub}})$ of hypothesis $i$ are $(0,1)$ before the first batch, both equal $P_i^{\mathrm{fMC}}$ once its pool is exhausted, and otherwise, after batch $l$, are a fixed function of $i$, $l$ and the number of revealed indicators equal to $1$, with $0\le p_i^{\mathrm{lb}}\le p_i^{\mathrm{ub}}\le1$. For every pool, every hypothesis $i$ and every batch $1\le l\le L$, the probability over the reveal order that $P_i^{\mathrm{fMC}}<p_i^{\mathrm{lb}}$, and the probability that $p_i^{\mathrm{ub}}<P_i^{\mathrm{fMC}}$, are each at most $\delta/(2mL)$, where $\delta>0$.

**The AMT algorithm.** At nominal level $\alpha\in[0,1]$, AMT starts from $\hat r=m$ with nothing revealed. A step does nothing when $\mathcal U=\{i:p_i^{\mathrm{lb}}\le\hat r\alpha/m<p_i^{\mathrm{ub}}\}$ is empty; otherwise it reveals the next batch of each $i\in\mathcal U$ and then applies $m+1$ times the update $\hat r\leftarrow\min\big(\hat r,\#\{i:p_i^{\mathrm{lb}}\le\hat r\alpha/m\}\big)$. After $mL+1$ steps it returns $\mathcal R^{\mathrm{AMT}}=\{i:p_i^{\mathrm{ub}}\le\hat r\alpha/m\}$. Let $\mathcal R^{\mathrm{fMC}}$ be the Benjamini–Hochberg rejection set at level $\alpha$ of $P_1^{\mathrm{fMC}},\dots,P_m^{\mathrm{fMC}}$.

**Theorem.** (1) For every pool and reveal order, AMT ends with $\mathcal U=\emptyset$ and $\hat r=\#\{i:p_i^{\mathrm{lb}}\le\hat r\alpha/m\}$. (2) For every pool, $\mathcal R^{\mathrm{AMT}}=\mathcal R^{\mathrm{fMC}}$ with probability at least $1-\delta$ over the reveal order. (3) For every probability law of the pool, with the reveal order independent of the pool, $\mathbb P(\mathcal R^{\mathrm{AMT}}=\mathcal R^{\mathrm{fMC}})\ge1-\delta$, and (4) the same bound holds conditionally on $(P_i^{\mathrm{fMC}})_{i}=p$ for every $p$ of positive probability. (5) If moreover the fMC p-values are measurable and independent under the pool law, and those of the true nulls $H_0$ are valid ($\mathbb P(P_i^{\mathrm{fMC}}\le t)\le t$ for $t\in[0,1]$), then $\mathrm{FDR}(\mathcal R^{\mathrm{AMT}})\le\alpha|H_0|/m+\delta$.

## Expansion

Statement prerequisites:

- [Benjamini–Hochberg rejection set](../../../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/bh-rejections.md)

Proof prerequisites:

- [Benjamini–Hochberg FDR control for super-uniform nulls](../../../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/integral-false-discovery-proportion-bh-r-2.md)

## Remarks

The source's claims beyond the statement above. Zhang, Zou and Tse (2019), Theorem 1: in addition, AMT keeps the FDR at or below $\pi_0\alpha+\delta$, with $\pi_0$ the proportion of nulls.

M. J. Zhang, J. Zou and D. Tse, arXiv:1902.00197v3, Section 4.1, Remark 1: in the argument for FDR control, $\delta$ can be neglected beside $\alpha$, as it is chosen to be an $o(1)$ term, for instance $\delta=\frac{1}{m}$; so $\pi_{0}\alpha+\delta\leq\alpha$ in most cases.

## Sources

- Martin J. Zhang, James Zou, David Tse. *Adaptive Monte Carlo Multiple Testing via Multi-Armed Bandits*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97 (2019), 7512–7522, <https://proceedings.mlr.press/v97/zhang19t.html>; preprint arXiv:1902.00197, <https://doi.org/10.48550/arXiv.1902.00197>: Section 2 (problem formulation), Algorithm 1, Section 3.1, Theorem 1 and Remark 1.
