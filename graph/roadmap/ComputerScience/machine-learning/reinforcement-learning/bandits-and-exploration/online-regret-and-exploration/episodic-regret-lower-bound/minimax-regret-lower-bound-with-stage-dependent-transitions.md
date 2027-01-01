# Minimax regret lower bound for episodic MDPs with stage-dependent transitions

Every learning algorithm has expected regret at least $\frac{1}{48\sqrt6}\sqrt{H^3SAT}$ after $T \ge HSA$ episodes on some episodic MDP with $S$ states, $A$ actions, horizon $H$, stage-dependent transitions and rewards in $[0,1]$, when $A \ge 2$, $S \ge 6$, $S$ and $A$ fit a full $A$-ary tree and $H \ge 3d$, where the tree has $d$ levels. Here $T$ counts episodes, not steps.

Assume $S \ge 6$, $A \ge 2$, that $S = 3 + (A^d - 1)/(A - 1)$ for an integer $d$, and that $H \ge 3d$. Consider [episodic MDPs](../episodic-mdp-with-stage-dependent-transitions.md) with $S$ states, $A$ actions, horizon $H$, stage-dependent kernels $p_h$ (written $P_h$ on the linked page), rewards $r_h(s, a) \in [0, 1]$ and an initial distribution $\mu$, and the [expected regret](../online-episodic-learning-and-regret.md) after $T$ episodes

$$
\mathcal{R}_T(\pi, M) = \mathbb{E}_{\pi, M}\Big[\sum_{t=1}^{T} \big(\rho^\star - \rho^{\pi, t}\big)\Big],
$$

where $\rho^\star = \mathbb{E}_{s \sim \mu}[V^\star(s)]$ and $\rho^{\pi,t}$ is the expected value, over $s \sim \mu$, of the possibly history-dependent algorithm $\pi$ in episode $t$ given the history before it. Then for every algorithm $\pi$ and every number of episodes $T \ge HSA$ there is such an MDP $M_{\pi,T}$, depending on both $\pi$ and $T$, with

$$
\mathcal{R}_T(\pi, M_{\pi,T}) \ge \frac{1}{48\sqrt{6}} \sqrt{H^3 S A T} .
$$

## Depends on

- [Online episodic learning and regret](../online-episodic-learning-and-regret.md)
- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

- [Hard instances for the episodic regret lower bound](hard-instances-for-the-episodic-regret-lower-bound.md)
- [Kullback–Leibler divergence between the histories of two episodic MDPs](kl-divergence-between-episode-histories.md)
- [Relative entropy bounds the binary relative entropy of expectations](../../../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-ge-binary-kl-of-expectations.md)
- [Pinsker's inequality for probability measures](../../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Bernoulli divergence near one half](bernoulli-divergence-near-one-half.md)

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132: Definition 1 (expected regret after $T$ episodes, p. 5 of the PMLR PDF), Assumption 1 (p. 6), and Theorem 9 and its proof (pp. 12–14). [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf)
