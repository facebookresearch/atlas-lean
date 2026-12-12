# FLAMBE learns low-rank MDP models

Under realizability of both embeddings, FLAMBE learns, with probability $1-\delta$, a model of a low-rank MDP of dimension $d$ that is $\varepsilon$-accurate in total variation on the state-action distribution of every policy at every step. It uses $\tilde O(H^{22}K^9d^7\log(|\Phi||\Upsilon|/\delta)/\varepsilon^{10})$ trajectories and runs in polynomial time given maximum-likelihood and sampling oracles.

**Setting.** $M$ is a [low-rank MDP](low-rank-mdp.md) of dimension $d$ and horizon $H$ with $K$ actions, and the finite classes $\Phi, \Upsilon$ contain $\phi^\star_h$ and $\mu^\star_h$ for every $h$ (Assumption 1). Each candidate pair $(\phi,\mu) \in \Phi\times\Upsilon$ satisfies the normalization of Definition 1 and is used as a transition kernel $\langle\phi(x,a),\mu(\cdot)\rangle$, as the oracles of [FLAMBE](flambe.md) presuppose. The goal is reward-free system identification: output $\hat M = (\hat\phi_{0:H-1}, \hat\mu_{0:H-1})$ satisfying condition (1) of the source, with $\lVert\cdot\rVert_{\mathrm{TV}}$ the [total variation distance](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md):

$$
\mathbb{E}\Big[\big\lVert \langle \hat\phi_h(x_h,a_h), \hat\mu_h(\cdot)\rangle - T_h(\cdot \mid x_h,a_h) \big\rVert_{\mathrm{TV}} \,\Big|\, \pi, M\Big] \le \varepsilon \qquad \text{for all policies } \pi \text{ and all } h.
$$

**Theorem.** Fix $\varepsilon \in (0,1)$ and $\delta \in (0,1)$. If $M$ is a low-rank MDP with dimension $d$ and horizon $H$ and Assumption 1 holds, then [FLAMBE](flambe.md) with the [elliptical planner](elliptical-planner.md) and appropriate $\beta$, $J_{\max}$ and $n$ computes a model $\hat M$ satisfying condition (1) with probability at least $1-\delta$. It collects in total

$$
\tilde O\Big(\frac{H^{22}K^9d^7\log(|\Phi||\Upsilon|/\delta)}{\varepsilon^{10}}\Big)
$$

trajectories and runs in polynomial time with polynomially many calls to MLE and SAMP.

The source's proof bounds the number of outer iterations in its Corollary 8, through its Lemma 26 at a regularization $\lambda < 1$, where the printed form of that lemma does not hold. With the [corrected elliptical potential bound](elliptical-potential-for-psd-matrices.md), the same argument goes through once the logarithm in the source's choice of $J_{\max}$, Eq. (4), becomes $\log(1 + 4H/(\lambda^2 K \sqrt{\varepsilon_{\mathrm{TV}}}))$ in place of $\log(1 + 4H/(\lambda K \sqrt{\varepsilon_{\mathrm{TV}}}))$. This enlarges $J_{\max}$ by at most a factor of $2$, so the stated $\tilde O$ bound and the polynomial running time are unchanged.

## Remarks

The source's claims beyond the statement above. It states a sharper bound under stronger hypotheses: "Theorem 3. Fix δ ∈ (0, 1). If M admits a simplex factorization with embedding dimension $d_{LV}$, Assumption 1 holds, and all φ ∈ Φ satisfy φ(x, a) ∈ ∆([$d_{LV}$]), then FLAMBE with Algorithm 3 as the subroutine and appropriate setting of $J_{\max}$ and n computes a model $\hat M$ such that (1) holds with probability at least 1 − δ. The total number of trajectories collected is $\tilde O(H^{11}K^5 d_{LV}^5 \log(|Φ||Υ|/δ)/ε^3)$." (Section 5.2, p. 9.) With the reachability Assumption 2, "∀h ∈ {0, . . . , H − 1}, z ∈ $Z_h$ : $\max_\pi$ P[$z_{h+1}$ = z | π, M] ≥ $η_{\min}$", it states: "Theorem 4. Fix δ ∈ (0, 1). In the setup of Theorem 3 with Assumption 2, a version of FLAMBE (described in Appendix D) computes a model $\hat M$ such that (1) holds with probability 1 − δ. The algorithm collects poly($d_{LV}$, H, K, 1/$η_{\min}$, 1/ε, log(|Φ||Υ|/δ)) trajectories and runs in polynomial time with H calls to MLE." (Section 5.2, p. 9.) That version does not use the sampling oracle. Theorem 4 and Assumption 2 appear only in the authors' arXiv version (v2), not in the NeurIPS 2020 version; that version is unrefereed.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)
- [FLAMBE](flambe.md)
- [Elliptical planner](elliptical-planner.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Total-variation bound for sequential maximum likelihood](sequential-mle-total-variation-bound.md)
- [Simulation lemma for low-rank models with an absorbing known set](simulation-lemma-for-low-rank-models.md)
- [Termination and coverage of the elliptical planner](elliptical-planner-guarantee.md)
- [Elliptical potential bound for positive semidefinite increments](elliptical-potential-for-psd-matrices.md)
- [Regret of LSVI-UCB in linear MDPs](regret-of-lsvi-ucb-in-linear-mdps.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Eq. (1), Lemma 1, Theorem 2 with footnote 5, Section 5.2 (the paragraph "Challenges in the analysis"), Theorems 3 and 4 with Assumption 2, Appendix B (Corollary 5, Lemmas 6–10, Corollary 8 with Eq. (4), and the parameter settings that end the proof of Theorem 2), Lemma 15 and Lemma 26. <https://arxiv.org/abs/2006.10814v2>
