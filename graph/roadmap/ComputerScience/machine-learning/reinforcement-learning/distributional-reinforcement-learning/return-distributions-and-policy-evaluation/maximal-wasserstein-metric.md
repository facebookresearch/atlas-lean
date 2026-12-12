# Maximal Wasserstein metric

The maximal $p$-Wasserstein metric between two return-distribution functions is the supremum of the $p$-Wasserstein distances between their components over all state–action pairs.

Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty, and let $p$ be a real number. Let $W_p$ be the [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md) on Borel probability measures on $\mathbb{R}$ with the metric $|s - t|$,

$$W_p(\nu, \nu') = \Bigl(\inf_\pi \int |s - t|^p \, \pi(ds, dt)\Bigr)^{1/p}$$

over the couplings $\pi$ of $\nu$ and $\nu'$, computed in $[0, \infty]$ with $1/0 = 0$ and $x^0 = 1$. For [return-distribution functions](return-distribution-function.md) $\eta$ and $\mu$, which assign a Borel probability measure on $\mathbb{R}$ to every state–action pair, define

$$\bar d_p(\eta, \mu) = \sup_{(x,a) \in \mathcal{X} \times \mathcal{A}} W_p\bigl(\eta^{(x,a)}, \mu^{(x,a)}\bigr) \in [0, \infty],$$

the supremum taken in $[0, \infty]$, so that it is $0$ when there is no state–action pair.

The source's setting, $1 \le p$ and value distributions with bounded moments, and Rowland and coauthors' finite state and action sets with $\mathscr{P}_p(\mathbb{R})$-valued functions, are special cases. Only real exponents are covered; the case $p = \infty$ is on the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md) page.

## Remarks

The source's claims beyond the statement above. Bellemare, Dabney and Munos state "Lemma 2. d̄p is a metric over value distributions." (Section 3.2, p. 3), and its proof begins "The only nontrivial property is the triangle inequality." (Appendix B). Rowland and coauthors write: "The supremum-$p$-Wasserstein metric $\bar{d}_p$ is defined on $\mathscr{P}_p(\mathbb{R})^{\mathcal{X}\times\mathcal{A}}$ by $\bar{d}_p(\eta, \mu) = \sup_{(x,a) \in \mathcal{X} \times \mathcal{A}} d_p(\eta^{(x,a)}, \mu^{(x,a)})$, for all $\eta, \mu \in \mathscr{P}_p(\mathbb{R})^{\mathcal{X}\times\mathcal{A}}$." (Section 2.3, Definition 2, p. 3). For a single pair of laws, Bellemare, Dabney and Munos add: "The infimum is attained by the inverse c.d.f. transform of a random variable $U$ uniformly distributed on $[0, 1]$: $d_p(F, G) = \|F^{-1}(U) - G^{-1}(U)\|_p$." (Section 3.2, p. 3).

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 3.2 (the metric $d_p$ and its maximal form $\bar d_p$) and Lemma 2, proved in Appendix B.
- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.3, Definition 2.
- C. Villani, *Optimal transport, old and new*, lecture notes for the 2005 Saint-Flour Probability Summer School, version of June 14, 2008 (title page dated June 13, 2008): Chapter 6, Definition 6.1, the proof after Example 6.3 that $W_p$ satisfies the axioms of a distance (possibly taking the value $+\infty$), and Definition 6.4 with the proof that $W_p$ is finite on measures with finite $p$-th moments, pp. 105–107.
