# Upper bound on the sample complexity of AMT

This page asks how many Monte Carlo samples the AMT algorithm draws on average to recover the Benjamini–Hochberg discoveries of the full Monte Carlo procedure, as the number of hypotheses grows and the ideal p-values follow a well-behaved distribution.

Work in the setting of [AMT recovering the full Monte Carlo BH discoveries](amt-recovers-full-monte-carlo-bh-discoveries.md). There are $m$ hypotheses. For hypothesis $i$ with observed test statistic $T_i^{\mathrm{obs}}$, the *ideal p-value* is $P_i^{\infty}=\mathbb P(T^{\mathrm{null}}\ge T_i^{\mathrm{obs}})$, where $T^{\mathrm{null}}$ is a test statistic drawn under the null hypothesis. The full Monte Carlo (fMC) procedure draws $n$ fMC samples per hypothesis, that is, $n$ i.i.d. null statistics $T_{i1}^{\mathrm{null}},\dots,T_{in}^{\mathrm{null}}$. It sets $B_{i,j}=\mathbf 1\{T_{ij}^{\mathrm{null}}\ge T_i^{\mathrm{obs}}\}$ and forms the fMC p-values $P_i^{\mathrm{fMC}}=\frac{1}{n+1}\bigl(1+\sum_{j=1}^n B_{i,j}\bigr)$. BH at level $\alpha$ applied to them has critical rank $r^*=\max\{r\in\{1,\dots,m\}:P^{\mathrm{fMC}}_{(r)}\le\frac{r}{m}\alpha\}$, where $P^{\mathrm{fMC}}_{(r)}$ is the $r$th smallest fMC p-value. Its threshold is $\tau^*=\frac{r^*}{m}\alpha$, and its set of fMC discoveries is $\mathcal R^{\mathrm{fMC}}=\{i:P_i^{\mathrm{fMC}}\le\tau^*\}$.

AMT (adaptive Monte Carlo multiple testing) draws MC samples adaptively. It keeps confidence bounds on each fMC p-value and an estimate of the BH threshold, and it stops sampling a hypothesis once its bounds lie on one side of that estimate. With probability at least $1-\delta$, its output equals $\mathcal R^{\mathrm{fMC}}$, where $\delta>0$ is its target failure probability. $N$ is the total number of MC samples an algorithm draws, and $\mathbb E[N]$ is its expectation over both the data and the MC sampling. The asymptotic regime is $m\to\infty$ with $n=\Omega(m)$. The ideal p-values have distribution function $F$, and $f$ is the density of $F$.

**Proposition.** Assume the ideal p-values are i.i.d. from an unknown distribution $F$ whose density $f$ is either constant ($f\equiv1$, all nulls) or continuous and monotonically decreasing (alternatives stochastically smaller than uniform). Running AMT with $\delta=\frac{1}{m\sqrt n}$ gives $\mathbb E[N]=\tilde O(\sqrt n\,m)$, where $\tilde O$ hides logarithmic factors in $m$ and $n$; the full bound is $\tilde O(\sqrt n\,m\log\tfrac1\delta+\delta mn)$.

## Expansion

The instance-wise bound (Theorem 2 of the source) charges hypothesis $p_{(i)}$ about $\min\{n,\ c\,p/\Delta_{(i)}^2\}$ samples. Here $p_{(i)}$ is the $i$th smallest fMC p-value, $\Delta_{(i)}=|p_{(i)}-\tfrac{i\vee r^*}{m}\alpha|$ (with $a\vee b=\max\{a,b\}$) is its gap to the relevant BH line, and $c=\Theta(\log(m/\delta))$. The reason is that a binomial proportion near $p$ is resolved to accuracy $\Delta$ after about $p/\Delta^2$ draws. Under the density assumption, the gaps of the $m$ ideal p-values to the limiting BH threshold are spread on a scale of $1/m$, and summing $\min\{n,1/\Delta^2\}$ over such gaps yields $\tilde O(\sqrt n\, m)$. In a Parkinson's disease GWAS (448,001 SNPs), this cut running time from about two months to about an hour.

## Depends on

- [AMT recovers the full Monte Carlo BH discoveries](amt-recovers-full-monte-carlo-bh-discoveries.md)
- [Benjamini–Hochberg rejection set](../../../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/bh-rejections.md)

## Proof depends on

None.

## Sources

- Martin J. Zhang, James Zou, David Tse. *Adaptive Monte Carlo Multiple Testing via Multi-Armed Bandits*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97 (2019), 7512–7522, <https://proceedings.mlr.press/v97/zhang19t.html>; preprint arXiv:1902.00197, <https://doi.org/10.48550/arXiv.1902.00197>: Proposition 1, with Remark 2.
