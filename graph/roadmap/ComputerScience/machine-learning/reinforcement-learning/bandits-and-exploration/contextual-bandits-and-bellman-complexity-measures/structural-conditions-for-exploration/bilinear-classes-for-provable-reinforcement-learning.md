# Bilinear classes: a structural framework for sample-efficient reinforcement learning

Bilinear classes, in which the Bellman error of a hypothesis is bounded by a bilinear form of low-dimensional embeddings that can be estimated from data, admit sample-efficient reinforcement learning and unify linear MDPs, low Bellman rank and related models.

**Theorem (bilinear classes).** Consider an episodic MDP $\mathcal{M}$ with horizon $H$, start state $s_0$ and a hypothesis class $\mathcal{H}$; each $f \in \mathcal{H}$ gives value functions $Q_{h,f}, V_{h,f}$ and its greedy policy $\pi_f$, and realizability holds with $f^* \in \mathcal{H}$. Let $\ell_f(o_h, g)$ be a discrepancy function of the observed transition $o_h = (r_h, s_h, a_h, s_{h+1})$ and $g \in \mathcal{H}$, and $\pi_{\mathrm{est}}(f)$ an estimation policy. Then $(\mathcal{H}, \ell, \Pi_{\mathrm{est}}, \mathcal{M})$ is a bilinear class if there are maps $W_h, X_h : \mathcal{H} \to \mathcal{V}$ into a Hilbert space such that for all $f, g \in \mathcal{H}$ and $h \in [H]$:

$$
\Bigl| \mathbb{E}_{a_{0:h} \sim \pi_f} \bigl[ Q_{h,f}(s_h, a_h) - r(s_h, a_h) - V_{h+1,f}(s_{h+1}) \bigr] \Bigr| \le \bigl| \langle W_h(f) - W_h(f^*), X_h(f) \rangle \bigr| ,
$$

$$
\Bigl| \mathbb{E}_{a_{0:h-1} \sim \pi_f} \mathbb{E}_{a_h \sim \pi_{\mathrm{est}}(f)} \, \ell_f(o_h, g) \Bigr| = \bigl| \langle W_h(g) - W_h(f^*), X_h(f) \rangle \bigr| .
$$

Assume uniform convergence of the discrepancies: there are $\varepsilon_{\mathrm{gen}}(m, \mathcal{H})$ and $\operatorname{conf}(\delta)$ such that for every distribution $\mu$ of transitions and $\delta \in (0, \frac12)$, with probability at least $1 - \delta$ over $m$ i.i.d. samples, $\sup_{g \in \mathcal{H}} |L_{D,f}(g) - L_{\mu,f}(g)| \le \varepsilon_{\mathrm{gen}}(m, \mathcal{H}) \operatorname{conf}(\delta)$, where $L$ denotes empirical and expected discrepancy.

1. (Finite dimension.) Suppose $X_h(f) \in \mathbb{R}^d$ for all $h, f$, with $\sup \|W_h(f)\|_2 \le B_W$ and $\sup \|X_h(f)\|_2 \le B_X$. Fix $\delta \in (0, \frac13)$ and a batch size $m$, let $\widetilde d_m = \bigl\lceil 3d \ln\bigl( 1 + 3 B_X^2 B_W^2 / \varepsilon_{\mathrm{gen}}(m, \mathcal{H})^2 \bigr) \bigr\rceil$, and run BiLin-UCB for $T = H \widetilde d_m$ iterations with confidence radius $R = \sqrt{T} \, \varepsilon_{\mathrm{gen}}(m, \mathcal{H}) \operatorname{conf}(\delta / (T H))$. With probability at least $1 - \delta$ it uses at most $m H T$ trajectories and returns $f$ with

$$
V^*(s_0) - V^{\pi_f}(s_0) \le 3 H \, \varepsilon_{\mathrm{gen}}(m, \mathcal{H}) \Bigl( 1 + \sqrt{\widetilde d_m} \Bigr) \operatorname{conf}\Bigl( \frac{\delta}{\widetilde d_m H} \Bigr) .
$$

2. (Finite class.) If moreover $|\mathcal{H}| > 1$, $d H \ge 2$ (so that $\ln(d H^2) > 0$), $B_X, B_W \ge 1$ and $\sup_f |\ell_f| \le H + 1$, then for $\delta \in (0, \frac13)$ and $\varepsilon \in (0, 1)$ there are absolute constants and a choice of $m$, $T$ and $R$ such that BiLin-UCB returns an $\varepsilon$-optimal policy with probability at least $1 - \delta$ using at most

$$
c \, \frac{d^2 H^7 \ln(d H^2) \ln|\mathcal{H}| \ln(1/\delta)}{\varepsilon^2} \, \ln^2\Bigl( \frac{d H B_X B_W \ln|\mathcal{H}| \ln(1/\delta)}{\varepsilon} \Bigr)
$$

trajectories.

## Expansion


The proof follows the elliptical-potential template: each optimistic iteration either has small true suboptimality, or by the first inequality its Bellman error under its own roll-in is large, which means $X_h(f_t)$ points in a direction not yet explored by previous $X_h(f_s)$; the second identity lets the version space eliminate hypotheses using data collected under $\pi_{\mathrm{est}}(f_t)$, and an elliptical-potential argument bounds the number of such iterations by order $\widetilde d_m$. Pages needed: the definition of a bilinear class and its discrepancy function, examples (linear MDPs, low Bellman rank, linear $Q^*/V^*$), the version-space construction and its uniform concentration, the optimism lemma, and the elliptical-potential iteration bound.

The proof first uses simultaneous discrepancy concentration to keep the optimal hypothesis feasible. Maximizing the predicted start-state value over the feasible set then gives optimism, and telescoping the Bellman residuals bounds each chosen policy's suboptimality by a sum of bilinear terms. Separate pages are still needed for the bilinear-class definition and its structural examples, the elliptical-potential argument that makes this sum small in some round, and the finite-class specialization via Hoeffding's inequality.

## Depends on

- [Contextual decision processes and Bellman rank](../bellman-rank.md)

## Proof depends on

- [Contextual decision processes and Bellman rank](../bellman-rank.md)
- [Simultaneous discrepancy concentration in BiLin-UCB](bilin-ucb-discrepancy-concentration.md)
- [Feasibility of the optimal hypothesis in BiLin-UCB](bilin-ucb-optimal-hypothesis-feasibility.md)
- [Optimism of the BiLin-UCB maximizer](bilin-ucb-optimism.md)
- [Bilinear regret bound for a BiLin-UCB iterate](bilin-ucb-bilinear-regret.md)

## Sources

- S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear classes: a structural framework for provable generalization in RL*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 2826-2836, 2021; numbering of arXiv:2103.10897v3, Definition 4.3, Assumption 5.1, Theorem 5.1 and Corollary 5.1. <https://arxiv.org/abs/2103.10897v3>
