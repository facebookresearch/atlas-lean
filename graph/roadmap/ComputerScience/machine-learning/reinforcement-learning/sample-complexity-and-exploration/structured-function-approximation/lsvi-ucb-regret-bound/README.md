# LSVI-UCB regret bound in linear MDPs

Let $(\mathcal{S},\mathcal{A},H,\mathbb{P},r)$ be a linear MDP of dimension $d\ge1$ and horizon $H\ge1$, with known measurable features $\phi$ satisfying $\lVert\phi(x,a)\rVert_2\le1$, a finite nonempty action set, deterministic rewards in $[0,1]$, stage-dependent kernels, the total-mass bounds $\max\{\lVert\mu_h(\mathcal{S})\rVert_2,\lVert\theta_h\rVert_2\}\le\sqrt d$, and integrated normalization $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal{S}\to[0,1]$. There is an absolute constant $c>0$ such that, for every $K\ge1$ and $p\in(0,1)$, LSVI-UCB with $\lambda=1$ and $\beta=c\,dH\sqrt\iota$ has regret $O(\sqrt{d^3H^3T\iota^2})$ over the $K$ episodes, whose initial states an adversary may choose, with probability at least $1-p$, where $T=KH$ and $\iota=\log(2dT/p)$. The bound is independent of the numbers of states and actions, and the algorithm runs in polynomial time.

## Idea

Uniform concentration for data-dependent value targets follows from a cover of the LSVI-UCB value-function class once those targets have the required absolute bound. On that event, the ridge estimate differs from every fixed policy's action value by a propagated next-stage value error and one confidence-radius residual. Backward induction makes the estimates optimistic. The regret then satisfies a recursive value-gap bound; Azuma–Hoeffding controls its martingale terms and the elliptical potential lemma controls the bonuses. The algorithm's one-sided cap does not supply the lower bound needed for the absolute-value estimate. A complete expansion must add a settling source or checked proof for that absolute estimate.

## Statements

- [Regret of LSVI-UCB in linear MDPs](regret-of-lsvi-ucb-in-linear-mdps.md)
- [Covering number of the LSVI-UCB value-function class](covering-number-of-the-lsvi-ucb-value-class.md): the uniform-concentration input
- [LSVI-UCB ridge-regression error decomposition](lsvi-ucb-ridge-regression-error-decomposition.md): the one-step comparison with any fixed policy
- [Optimism of LSVI-UCB on the good event](optimism-of-lsvi-ucb-on-the-good-event.md): the backward induction

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020; journal version *Mathematics of Operations Research* 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). Numbering and page locators follow [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2): Theorem 3.1, Appendix B (Lemmas B.1–B.6), and Appendix D (Lemmas D.3–D.6).
- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", *Advances in Neural Information Processing Systems* 33, 2020. [arXiv:2006.10814v2](https://arxiv.org/abs/2006.10814v2): Definition 1 and its footnote on integrated normalization, and Lemma 15.
