# Regret bound for UCBVI with Bernstein bonuses

Let $S,A,H,K$ be positive integers. Consider a stationary episodic Markov decision process
with $S$ states, $A$ actions, horizon $H$, unknown transition kernel $P(\cdot\mid x,a)$ and
known deterministic reward $R(x,a)\in[0,1]$, both independent of the stage. The environment
chooses the initial state $x_{k,1}$ arbitrarily in each episode $k$.

Fix $0<\delta<1$ and run upper confidence bound value iteration with the Bernstein–Freedman
bonus (UCBVI-BF) for $K$ episodes, a total of $T=KH$ steps. Use the UCBVI-BF branch of
[Upper confidence bound value iteration (UCBVI)](upper-confidence-bound-value-iteration.md):
Algorithm 4 uses $L'=\ln(5SAT/\delta)$ in the bonus, whereas the regret bound uses
$L=\ln(5HSAT/\delta)$.

Write $\pi_k$ for the policy played in episode $k$, and $V_1^\star$ and $V_1^{\pi_k}$ for
the optimal and policy values from the first stage in the true process. Stages here are
numbered $1,\ldots,H$, starting at $1$ rather than $0$ as on the value pages. Azar, Osband
and Munos state that with probability at least $1-\delta$,

$$
\mathrm{Regret}(K)=\sum_{k=1}^K
\bigl(V_1^\star(x_{k,1})-V_1^{\pi_k}(x_{k,1})\bigr)
\le 30HL\sqrt{SAK}+2500H^2S^2AL^2+4H^{3/2}\sqrt{KL}.
$$

Theorem 2 writes $\delta>0$; for $\delta\ge 1$ the probability guarantee is vacuous where
the formulas are defined. The finite-time inequality has no lower threshold on $T$ beyond
$T=KH$. For $T\ge H^3S^3A$ and $SA\ge H$, the stated bound is
$\widetilde O(\sqrt{HSAT})$, suppressing logarithmic factors.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](is-stationary.md)
- [Online episodic learning and regret](online-episodic-learning-and-regret.md)
- [Upper confidence bound value iteration (UCBVI)](upper-confidence-bound-value-iteration.md)
- [Value of a Markov policy in a tabular episodic MDP](value.md)
- [Optimal value of a tabular episodic MDP](optimal-value.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Surrogate regret of UCBVI](ucbvi-surrogate-regret.md)
- [Optimism and the surrogate regret bound for UCBVI-BF](ucbvi-bf-optimism-and-surrogate-bound.md)

## Remarks

The source's claims beyond the statement above. Azar, Osband and Munos compare the large-sample
rate with the lower bound they attribute to Osband and Van Roy; they distinguish the weakly
communicating setting of Jaksch, Ortner and Auer (§1, footnote 1; §4, after Theorem 2).
Jin, Allen-Zhu, Bubeck and Jordan report $\widetilde O(\sqrt{H^2SAT})$ for UCBVI with
stage-dependent transitions, omitting lower-order terms for sufficiently large $T$
(Table 1 and footnote 2). See also [Minimax regret lower bound for episodic MDPs with stage-dependent transitions](episodic-minimax-regret-lower-bound.md) and [Minimax-optimal episodic regret without burn-in](minimax-regret-without-burn-in.md).

## Sources

- M. G. Azar, I. Osband and R. Munos, [*Minimax Regret Bounds for Reinforcement Learning*](https://proceedings.mlr.press/v70/azar17a/azar17a.pdf), ICML 2017, PMLR 70, §2, Assumption 1 and the regret definition; §3, Algorithms 1, 2 and 4; §4, Theorem 2 and the paragraph following it; §1, footnote 1 (lower bound comparison).
- M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, [arXiv:1703.05449v2](https://arxiv.org/pdf/1703.05449v2), §4, Theorem 2 and the following paragraph.
- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, [*Is Q-learning Provably Efficient?*](https://proceedings.neurips.cc/paper_files/paper/2018/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf), NeurIPS 2018, Table 1 and footnote 2 (stage-dependent comparison).
