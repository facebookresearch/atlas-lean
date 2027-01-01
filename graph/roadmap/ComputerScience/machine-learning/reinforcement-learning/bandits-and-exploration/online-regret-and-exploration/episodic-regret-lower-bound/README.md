# Episodic regret lower bound

The minimax regret lower bound of Domingues, Ménard, Kaufmann and Valko for episodic MDPs with stage-dependent
transitions, with the hard instances and the change-of-distribution lemmas its proof uses.

- [Minimax regret lower bound for episodic MDPs with stage-dependent transitions](minimax-regret-lower-bound-with-stage-dependent-transitions.md)
- [Hard instances for the episodic regret lower bound](hard-instances-for-the-episodic-regret-lower-bound.md)
- [Kullback–Leibler divergence between the histories of two episodic MDPs](kl-divergence-between-episode-histories.md)
- [Bernoulli divergence near one half](bernoulli-divergence-near-one-half.md)

## About the bound

With $T$ episodes there are $TH$ steps, so the bound reads $\Omega(\sqrt{H^2 S A \cdot TH})$ in steps; it is the bound Jin, Allen-Zhu, Bubeck and Jordan sketched, here with a complete proof and a different construction. In the same paper, Appendix D drops the arithmetic condition on $S$: if $S \ge 11$, $A \ge 4$ and $H \ge 6$, then for every $T \ge HSA$ some MDP $M_{\pi,T}$ has $\mathcal{R}_T(\pi, M_{\pi,T}) \ge c_3\sqrt{\min(S, A^{H/3 - 2})}\sqrt{H^3AT}$ with an absolute constant $c_3$ (Theorem 12). With stage-independent transitions the same method gives order $\sqrt{H^2SAT}$ only (Appendix C), which is why upper bounds for stationary models, such as the [Bernstein bound for UCBVI](../ucbvi-bernstein-regret-bound.md), can be smaller.

The hard instances behave like a bandit with about $HSA$ arms. The agent starts in a waiting state, which it may leave earlier and must leave by stage $\bar H + 1$; it then descends a full $A$-ary tree of depth $d - 1$ to a leaf, and from the leaf an action moves it to an absorbing good state, the only rewarding state (reward $1$ per stage once a fixed stage is reached), or to an absorbing bad state with reward $0$. All leaf actions lead to the good state with probability $1/2$, except one triple (stage, leaf, action) that adds $\varepsilon$. The proof compares each instance with the reference instance without the extra $\varepsilon$: the Kullback–Leibler divergence between the two laws of $T$ episodes equals the expected number of plays of the special triple times a Bernoulli divergence, the data-processing inequality and Pinsker's inequality bound how much the expected number of plays can change, and averaging over the $\Theta(\bar H SA)$ triples with $\bar H = \lfloor H/3 \rfloor$ gives the bound. The gap $\varepsilon$ is tuned to $T$, of order $\sqrt{\bar H SA/T}$, so the hard instance changes with $T$; no single MDP is claimed to be hard for all $T$.

The companion sample-complexity result in the same paper (Theorem 7) states that an $(\varepsilon, \delta)$-PAC algorithm for best-policy identification needs at least $\frac{1}{3456}\frac{H^3SA}{\varepsilon^2}\log\frac1\delta$ episodes in expectation on some such MDP, for $0 < \varepsilon \le H/24$, $H \ge 4$ and $0 < \delta \le 1/16$.

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132: Section 1 (p. 3 of the PMLR PDF), Section 3.1, Theorem 7 (p. 9), Appendix C (p. 18) and Theorem 12 in Appendix D (p. 20). [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf)
- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?", NeurIPS 2018, Theorem 4 (the lower bound $\Omega(\sqrt{H^2SAT})$ in steps, with a proof sketch in Appendix D of the full version arXiv:1807.03765v1). [PDF](https://proceedings.neurips.cc/paper_files/paper/2018/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf)
