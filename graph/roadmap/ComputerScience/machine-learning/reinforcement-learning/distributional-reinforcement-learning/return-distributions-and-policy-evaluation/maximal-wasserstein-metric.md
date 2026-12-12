# Maximal Wasserstein metric

The maximal $p$-Wasserstein expression between two return-distribution functions is the supremum of the values of $W_p$ between their components over all state–action pairs; for $p \ge 1$ it is an extended metric, finite for finite index sets with finite $p$-th moments. Other real $p$ use only the formula.

Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty, and let $p$ be a real number. Let $W_p$ be the [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md) on Borel probability measures on $\mathbb{R}$ with the metric $|s - t|$,

$$W_p(\nu, \nu') = \Bigl(\inf_\pi \int |s - t|^p \, \pi(ds, dt)\Bigr)^{1/p}$$

over the couplings $\pi$ of $\nu$ and $\nu'$, computed in $[0, \infty]$. The outer exponent $1/p$ uses real division and is $0$ when $p=0$. For extended nonnegative powers, $t^0=1$ and, for $r<0$, $0^r=\infty$ and $\infty^r=0$. For real $p < 1$ this is only a formula, not a distance. For [return-distribution functions](return-distribution-function.md) $\eta$ and $\mu$, which assign a Borel probability measure on $\mathbb{R}$ to every state–action pair, define

$$\bar d_p(\eta, \mu) = \sup_{(x,a) \in \mathcal{X} \times \mathcal{A}} W_p\bigl(\eta^{(x,a)}, \mu^{(x,a)}\bigr) \in [0, \infty],$$

the supremum taken in $[0, \infty]$, so that it is $0$ when there is no state–action pair. It is a metric only in the sense stated above, for $p \ge 1$.

The source's setting, $1 \le p$ and value distributions with bounded moments, and Rowland and coauthors' finite state and action sets with $\mathscr{P}_p(\mathbb{R})$-valued functions, are special cases. Only real exponents are covered; the case $p = \infty$ is on the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md) page.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 3.2 (the metric $d_p$ and its maximal form $\bar d_p$) and Lemma 2, proved in Appendix B.
- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.3, Definition 2.
- C. Villani, *Optimal transport, old and new*, lecture notes for the 2005 Saint-Flour Probability Summer School, version of June 14, 2008 (title page dated June 13, 2008): Chapter 6, Definition 6.1, the proof after Example 6.3 that $W_p$ satisfies the axioms of a distance (possibly taking the value $+\infty$), and Definition 6.4 with the proof that $W_p$ is finite on measures with finite $p$-th moments, pp. 105–107.
