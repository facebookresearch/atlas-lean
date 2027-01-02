# A limitation of the PAC-Bayes framework

For one-dimensional thresholds over a large domain, every learner has a hard realizable distribution on which, for each fixed prior, with constant probability either its posterior is far in KL divergence from that prior or its Gibbs risk is large.

Let $\mathcal{T}_N$ be thresholds on $[N]$. A (randomized) learner $\mathcal{A}$ maps samples $S$ of size $m$ to distributions $Q_S$ over $\mathcal{T}_N$; a prior $P$ is any distribution over $\mathcal{T}_N$ chosen independently of $S$, and $L_D(Q) = \mathbb{E}_{h \sim Q}\Pr_{(x,y)\sim D}(h(x) \ne y)$ is the Gibbs risk.

**Theorem (Livni-Moran).** For every $m$ there is a function $g_m$ with $g_m(N) \to \infty$ as $N \to \infty$ such that for every learner $\mathcal{A}$ there is a realizable distribution $D$ (depending on $\mathcal{A}$ but not on the prior) with the following property: for every prior $P$,

$$
\Pr_{S \sim D^m}\Big( \mathrm{KL}(Q_S \,\|\, P) \ge g_m(N) \ \text{ or } \ L_D(Q_S) > \tfrac{1}{4} \Big) \ge \frac{1}{16} .
$$

Consequently no PAC-Bayes bound of the form $L_D(Q_S) \le \hat L_S(Q_S) + O\big(\sqrt{(\mathrm{KL}(Q_S\|P) + \log(1/\delta))/m}\big)$ can certify, with confidence above $15/16$ and uniformly in $N$, the learnability of thresholds, although thresholds have VC dimension $1$.

## Expansion

The proof is Ramsey-theoretic: for $N$ very large relative to $m$, the learner's behavior on sample configurations can be made homogeneous on a large subset of the domain, on which the posterior must either concentrate near sample points in a data-dependent way (forcing large KL divergence from any fixed prior) or fail to fit the target, giving large Gibbs risk. The theorem is a statement about a single event of probability at least $1/16$; it does not assert an expectation bound on the KL divergence. A good expansion adds pages for the PAC-Bayes certificate and the Ramsey argument for thresholds.

## Depends on

- [PAC-Bayes bound (McAllester form)](../../pac-bayes-bounds/pac-bayes-bound-in-mcallester-form.md)
- [Littlestone Dimension](../../../pac-learning/replicable-private-and-universal-learning/littlestone-dimension.md)

## Proof depends on

- [PAC-Bayes bound (McAllester form)](../../pac-bayes-bounds/pac-bayes-bound-in-mcallester-form.md)

## Sources

- Roi Livni, Shay Moran, *A limitation of the PAC-Bayes framework*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020) (2020), Section 3, Theorem 2 and Corollary 1 (the either-or lower bound for thresholds). [https://proceedings.neurips.cc/paper_files/paper/2020/hash/ec79d4bed810ed64267d169b0d37373e-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2020/hash/ec79d4bed810ed64267d169b0d37373e-Abstract.html)
