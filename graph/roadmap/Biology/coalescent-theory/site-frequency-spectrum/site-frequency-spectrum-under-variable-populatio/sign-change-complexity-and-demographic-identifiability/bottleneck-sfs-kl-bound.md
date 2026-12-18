# One-site spectrum divergence across a bottleneck

Fix a piecewise-constant bottleneck family $\mathcal F_{I,J}$ with integer epoch counts $I,J\ge1$, bottleneck end time $t_I$, bottleneck duration $\tau_B>0$, bottleneck size $\varepsilon>0$, and jump increment $\delta>0$. Each member is indexed by a vector of jump indicators $w=(w_0,\ldots,w_{J-1})\in\{0,1\}^J$, with $w_j$ indicating whether the increment is taken at $t_{I+j}$. Let $\eta,\zeta\in\mathcal F_{I,J}$ satisfy $\max_{t\ge t_I}\eta(t)\le\min_{t\ge t_I}\zeta(t)$. For each integer $n\ge2$, let $\xi_{n,b}(\rho)$ be the probability that a segregating site has $b$ derived copies among the $n$ sampled lineages under history $\rho$, for $1\le b<n$, in the neutral Kingman coalescent with pairwise rate $1/\rho(t)$ and infinite-sites mutation. The one-site KL divergence, with natural logarithms, satisfies

$$
\sum_{b=1}^{n-1}\xi_{n,b}(\eta)\log\frac{\xi_{n,b}(\eta)}{\xi_{n,b}(\zeta)}\le \frac{J\delta}{\varepsilon}\exp\!\left(-\frac{\tau_B}{\varepsilon}\right).
$$

The order condition includes the pair formed by taking all jump indicators zero for $\eta$ and all jump indicators one for $\zeta$.

## Depends on

- [Piecewise-constant bottleneck family](piecewise-constant-bottleneck-family.md)
- [Certified evaluation of the expected site frequency spectrum for piecewise-constant population size](../certified-evaluation-of-the-expected-sfs-for-pie.md)

## Proof depends on

- [First-coalescence bound for ordered bottleneck histories](bottleneck-first-coalescence-bound.md)
- [An expected tree-length bound on one-site spectrum divergence](ordered-histories-sfs-kl-bound.md)

## Sources

- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112, arXiv:1505.04228v1, §3.2, Theorem 3, equation (12); §5, envelope histories in the proof of Lemma 2 and proof of Theorem 3, preprint pp. 11–13.
