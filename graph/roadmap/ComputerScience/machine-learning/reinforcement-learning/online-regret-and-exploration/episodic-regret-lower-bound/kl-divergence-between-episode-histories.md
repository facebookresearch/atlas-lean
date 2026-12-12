# Kullback–Leibler divergence between the histories of two episodic MDPs

Let $M$ and $M'$ be [episodic MDPs](../episodic-mdp-with-stage-dependent-transitions.md) with the same finite state set
$\mathcal S$, action set $\mathcal A$, horizon $H$, initial distribution $\mu$ and rewards, whose transition kernels
$p_h$ and $p'_h$ satisfy $p_h(\cdot \mid s, a) \ll p'_h(\cdot \mid s, a)$ for every stage $h$, state $s$ and action
$a$. Let $\pi = (\pi^t_h)_{t \ge 1, h \in [H]}$ be a history-dependent algorithm: in episode $t$ at stage $h$ it draws
the action $A^t_h$ from a distribution $\pi^t_h(\cdot \mid I^t_h)$ on $\mathcal A$, where
$I^t_h = (S^1_1, A^1_1, \dots, S^1_H, \dots, S^t_1, A^t_1, \dots, S^t_h)$ lists the states and actions observed so far,
without the actions taken at the last stage $H$ of earlier episodes;
the first state of each episode is drawn from $\mu$ and $S^t_{h+1}$ from $p_h(\cdot \mid S^t_h, A^t_h)$ in $M$, or from
$p'_h(\cdot \mid S^t_h, A^t_h)$ in $M'$.

Fix a number of episodes $T \ge 1$, let $\mathbb P_M$ and $\mathbb P_{M'}$ be the laws of the history $I^T_H$ of the
first $T$ episodes when $\pi$ interacts with $M$ and with $M'$ (probability distributions on a finite set), and let
$N^T_{h,s,a} = \sum_{t=1}^{T} \mathbf 1\{(S^t_h, A^t_h) = (s, a)\}$ count the episodes in which the pair $(s, a)$ is met at
stage $h$. Then

$$\mathrm{KL}\bigl(\mathbb P_M, \mathbb P_{M'}\bigr) = \sum_{s \in \mathcal S} \sum_{a \in \mathcal A} \sum_{h = 1}^{H - 1}
\mathbb E_M\bigl[N^T_{h,s,a}\bigr] \, \mathrm{KL}\bigl(p_h(\cdot \mid s, a), p'_h(\cdot \mid s, a)\bigr),$$

where $\mathbb E_M$ is the expectation when $\pi$ interacts with $M$. The stages run up to $H - 1$ because the history
ends with the state $S^T_H$ of the last stage.

## Remarks

The source's claims beyond the statement above. The source states the identity for a random number of episodes: "for
any stopping time τ with respect to $(\mathcal F^t_H)_{t \ge 1}$ that satisfies $\mathbb P_M[\tau < \infty] = 1$", with
$I^\tau_H$ and $N^\tau_{h,s,a}$ in place of $I^T_H$ and $N^T_{h,s,a}$ (Lemma 5, p. 8 of the PMLR PDF). Its proof
(Appendix A) applies Lemma 13 (Appendix E), an optional-stopping identity stated for almost surely finite stopping
times. The page states the case of a fixed number $T$ of episodes, which is the case the
[regret lower bound](minimax-regret-lower-bound-with-stage-dependent-transitions.md) uses.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Chain rule for the relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Section 2 (the probabilistic model and the histories $I^t_h$, pp. 4–5 of the PMLR PDF), Definition 4 and
  Lemma 5 (p. 8), and the proof of Lemma 5 in Appendix A (p. 17).
