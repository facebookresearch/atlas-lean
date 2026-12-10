# Sample lower bound for delta-correct algorithms

This page asks how many Monte Carlo samples any algorithm must draw on average if it is to recover the Benjamini–Hochberg discoveries of the full Monte Carlo procedure with high probability, whatever the fMC p-values turn out to be.

There are $m$ hypotheses. For hypothesis $i$ with observed test statistic $T_i^{\mathrm{obs}}$, the *ideal p-value* is $P_i^{\infty}=\mathbb P(T^{\mathrm{null}}\ge T_i^{\mathrm{obs}})$, where $T^{\mathrm{null}}$ is a test statistic drawn under the null hypothesis. The full Monte Carlo (fMC) procedure draws $n$ fMC samples per hypothesis, that is, $n$ i.i.d. null statistics $T_{i1}^{\mathrm{null}},\dots,T_{in}^{\mathrm{null}}$. It sets $B_{i,j}=\mathbf 1\{T_{ij}^{\mathrm{null}}\ge T_i^{\mathrm{obs}}\}$ and forms the fMC p-values $P_i^{\mathrm{fMC}}=\frac{1}{n+1}\bigl(1+\sum_{j=1}^n B_{i,j}\bigr)$. BH at level $\alpha$ applied to them has critical rank $r^*=\max\{r\in\{1,\dots,m\}:P^{\mathrm{fMC}}_{(r)}\le\frac{r}{m}\alpha\}$, where $P^{\mathrm{fMC}}_{(r)}$ is the $r$th smallest fMC p-value. Its threshold is $\tau^*=\frac{r^*}{m}\alpha$, and its set of fMC discoveries is $\mathcal R^{\mathrm{fMC}}=\{i:P_i^{\mathrm{fMC}}\le\tau^*\}$.

$N$ is the total number of MC samples an algorithm draws, and $\mathbb E[N]$ is its expectation over both the data and the MC sampling. Call an algorithm *$\delta$-correct* if, conditionally on any set of fMC p-values, it outputs $\mathcal R^{\mathrm{fMC}}$ with probability at least $1-\delta$. The ideal p-values have distribution $F(p)=\pi_0 p+(1-\pi_0)F_1(p)$, a mixture of the uniform null distribution and an alternative distribution $F_1$, where $\pi_0$ is the null proportion. The asymptotic regime is $m\to\infty$ with $n=\Omega(m)$.

**Theorem.** Assume the ideal p-values are i.i.d. from an unknown distribution with null proportion $\pi_0>0$. There is $\delta_0>0$ such that for every $\delta<\delta_0$, every $\delta$-correct algorithm satisfies $\mathbb E[N]=\tilde\Omega(\sqrt n\,m)$, where $\tilde\Omega$ hides logarithmic factors in $m$ and $n$.

## Expansion

Any correct algorithm must essentially exhaust the $n$ samples of each hypothesis whose fMC p-value lies within $c_1/\sqrt n$ above $\tau^*$, for some constant $c_1>0$ (Lemma 2 of the source). With $\pi_0>0$ there are on the order of $m/\sqrt n$ such hypotheses, which together cost $\Omega(\sqrt n\,m)$ samples.

## Depends on

- [Benjamini–Hochberg rejection set](../../../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/bh-rejections.md)

## Proof depends on

None.

## Sources

- Martin J. Zhang, James Zou, David Tse. *Adaptive Monte Carlo Multiple Testing via Multi-Armed Bandits*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97 (2019), 7512–7522, <https://proceedings.mlr.press/v97/zhang19t.html>; preprint arXiv:1902.00197, <https://doi.org/10.48550/arXiv.1902.00197>: Theorem 3.
