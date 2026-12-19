# FLAMBE learns low-rank MDP models

Under realizability of both embeddings, FLAMBE learns, with probability $1-\delta$, a model of a low-rank MDP of dimension $d$ that is $\varepsilon$-accurate in total variation on the state-action distribution of every policy at every step. It uses $\tilde O(H^{22}K^9d^7\log(|\Phi||\Upsilon|/\delta)/\varepsilon^{10})$ trajectories and runs in polynomial time given maximum-likelihood and sampling oracles.

**Setting.** $M$ is a [low-rank MDP](low-rank-mdp.md) of dimension $d$ and horizon $H$ with $K$ actions, and the finite classes $\Phi, \Upsilon$ contain $\phi^\star_h$ and $\mu^\star_h$ for every $h$, so that $M$ is [realizable](../is-low-rank-realizable.md) by them (Assumption 1). Each candidate pair $(\phi,\mu) \in \Phi\times\Upsilon$ satisfies the normalization of Definition 1 and is used as a transition kernel $\langle\phi(x,a),\mu(\cdot)\rangle$, as the oracles of [FLAMBE](flambe.md) presuppose. The goal is reward-free system identification: output a model $\hat M = (\hat\phi_{0:H-1}, \hat\mu_{0:H-1})$ that is [uniformly $\varepsilon$-accurate](../is-uniformly-accurate-model.md), which is condition (1) of the source.

**Theorem.** Fix $\varepsilon \in (0,1)$ and $\delta \in (0,1)$. If $M$ is a low-rank MDP with dimension $d$ and horizon $H$ and Assumption 1 holds, then [FLAMBE](flambe.md) with the [elliptical planner](elliptical-planner.md) and appropriate $\beta$, $J_{\max}$ and $n$ computes a uniformly $\varepsilon$-accurate model $\hat M$ with probability at least $1-\delta$. It collects in total

$$
\tilde O\Big(\frac{H^{22}K^9d^7\log(|\Phi||\Upsilon|/\delta)}{\varepsilon^{10}}\Big)
$$

trajectories and runs in polynomial time with polynomially many calls to MLE and SAMP.

## Remarks

The source's claims beyond the statement above. "FLAMBE does not require any reachability assumptions, unlike these previous results" and "our bound scales with the number of actions $K$" (Section 5.2, p. 8). Under stronger hypotheses: "Theorem 3. Fix $\delta \in (0, 1)$. If $M$ admits a simplex factorization with embedding dimension $d_{LV}$, Assumption 1 holds, and all $\phi \in \Phi$ satisfy $\phi(x, a) \in \Delta([d_{LV}])$, then FLAMBE with Algorithm 3 as the subroutine and appropriate setting of $J_{\max}$ and $n$ computes a model $\hat M$ such that (1) holds with probability at least $1 - \delta$. The total number of trajectories collected is $\tilde O\big(H^{11} K^5 d_{LV}^5 \log(|\Phi||\Upsilon|/\delta)/\varepsilon^3\big)$." (Section 5.2, p. 9.) With "Assumption 2 (Reachability). There exists a constant $\eta_{\min} > 0$ such that $\forall h \in \{0, \dots, H - 1\}, z \in \mathcal Z_h : \max_\pi \mathbb P[z_{h+1} = z \mid \pi, M] \ge \eta_{\min}$": "Theorem 4. Fix $\delta \in (0, 1)$. In the setup of Theorem 3 with Assumption 2, a version of FLAMBE (described in Appendix D) computes a model $\hat M$ such that (1) holds with probability $1 - \delta$. The algorithm collects $\mathrm{poly}(d_{LV}, H, K, 1/\eta_{\min}, 1/\varepsilon, \log(|\Phi||\Upsilon|/\delta))$ trajectories and runs in polynomial time with $H$ calls to MLE." and "this instantiation of FLAMBE does not require that the function classes support efficient sampling, i.e., we do not use SAMP" (Section 5.2, p. 9). Theorem 4 and Assumption 2 appear only in the authors' arXiv version (v2), not in the NeurIPS 2020 version; that version is unrefereed.

## Expansion

This page becomes ready once the proof prerequisite below has a page, linked under `## Proof depends on`.

- Proof prerequisite: a bound on $\sum_{t=1}^{T} \operatorname{tr}(X_t M_{t-1}^{-1})$ for positive semidefinite $X_t$ with $\operatorname{tr}(X_t) \le 1$ and $M_0 = \lambda I$ with $0 < \lambda < 1$, which the source applies through Lemma 26 in the proof of Corollary 8 to bound the number of outer iterations. A page needs a source that settles it.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)
- [Realizability of a low-rank MDP by finite classes of embeddings](../is-low-rank-realizable.md)
- [Uniformly accurate model of an episodic MDP](../is-uniformly-accurate-model.md)
- [FLAMBE](flambe.md)
- [Elliptical planner](elliptical-planner.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Total-variation bound for sequential maximum likelihood](sequential-mle-total-variation-bound.md)
- [Simulation lemma for low-rank models with an absorbing known set](simulation-lemma-for-low-rank-models.md)
- [Termination and coverage of the elliptical planner](elliptical-planner-guarantee.md)
- [Regret of LSVI-UCB in linear MDPs](regret-of-lsvi-ucb-in-linear-mdps.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Proof outline

The source names three steps (Section 5.2, "Challenges in the analysis"). First, maximum likelihood over $\Phi \times \Upsilon$ makes each learned $\hat T_h$ accurate in total variation on the data distribution of the exploratory policies ([sequential maximum likelihood](sequential-mle-total-variation-bound.md)). Second, the low rank of $T_h$ transfers this error to any policy $\pi$, up to the probability that $\pi$ reaches true features $\phi^\star_{h-1}$ with large $\phi^{\star\mathsf T}_{h-1} \Sigma_{h-1}^{-1} \phi^\star_{h-1}$, where $\Sigma_{h-1}$ is the second-moment matrix of the exploratory policies ([simulation lemma](simulation-lemma-for-low-rank-models.md)). Third, the [elliptical planner](elliptical-planner-guarantee.md), run on the learned features $\hat\phi_{h-2}$ and followed by a random action, either explores a new direction or certifies uniform accuracy, and an elliptical potential argument bounds the number of exploring iterations. The planner's optimization over all policies in the learned model is carried out by running LSVI-UCB there through the sampling oracle ([regret of LSVI-UCB](regret-of-lsvi-ucb-in-linear-mdps.md); Lemma 15 of the source).

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Eq. (1), Lemma 1, Theorem 2 with footnote 5, Section 5.2 (the comparison with prior work, p. 8, and the paragraph "Challenges in the analysis", p. 10), Theorems 3 and 4 with Assumption 2, Appendix B (Corollary 5, Lemmas 6–10, Corollary 8 with Eq. (4), and the parameter settings that end the proof of Theorem 2), Lemma 15 and Lemma 26. <https://arxiv.org/abs/2006.10814v2>
