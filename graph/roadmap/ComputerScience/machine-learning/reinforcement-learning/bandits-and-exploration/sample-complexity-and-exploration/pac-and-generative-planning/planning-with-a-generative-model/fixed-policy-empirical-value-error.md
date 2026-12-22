# Empirical value error for a fixed policy

Consider a finite discounted MDP with nonempty state and action sets $S,A$, transition kernel $P$, known rewards in $[0,1]$ and $0<\gamma<1$. Fix a deterministic stationary policy $\pi:S\to A$ independently of the data. Write $V^\pi$ and $\widehat V^\pi$ for its values with the true kernel and the empirical kernel from $N\ge1$ independent generative samples per state-action pair, respectively. The rewards are unchanged.

Let $P_\pi(s,t)=P(t\mid s,\pi(s))$, let $I$ be the identity on state vectors and set

$$w(s)=\sqrt{\sum_{t\in S}P_\pi(s,t)V^\pi(t)^2-\left(\sum_{t\in S}P_\pi(s,t)V^\pi(t)\right)^2}.$$

Write $\|v\|_\infty=\max_{s\in S}|v(s)|$. For $0<\delta<1$, put $L=\log(4|S|\log(e/(1-\gamma))/\delta)$. If $N\ge 32e^2 L/(1-\gamma)$, then with probability at least $1-\delta$,

$$\begin{aligned}
\|\widehat V^\pi-V^\pi\|_\infty
&\le 4\gamma\sqrt{\frac{2L}{N}}\,\|(I-\gamma P_\pi)^{-1}w\|_\infty
+\frac{2\gamma L}{(1-\gamma)N}\|V^\pi\|_\infty \\
&\le 6\sqrt{\frac{2L}{N(1-\gamma)^3}}.
\end{aligned}$$

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Transition matrix of a stationary policy](../../../../../../heuristic-search-and-planning/stochastic-shortest-path-problems/transition-matrix.md)

## Proof depends on

- [A policy's value satisfies its Bellman equation](../../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md)
- [Simulation lemma](../../../../simulation-lemma/stoch-value-sub-stoch-value-eq.md)
- [The transition matrix of a deterministic policy is its policy kernel](../../../../../../heuristic-search-and-planning/stochastic-shortest-path-problems/policy-kernel-of-det.md)
- [Compatibility with deterministic policies](../../../../stochastic-policies-and-discounted-occupancy/stoch-value-of-det.md)
- [Finite Jensen inequality for concave functions](../../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [The Abel resolvent of a stochastic matrix is stochastic](../../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/smul-inv-one-sub-smul-mem-row-stochastic.md)
- [Bernstein's inequality](../../../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [Total-variance bound](../total-variance-bound.md)
- [Values of bounded rewards are bounded](../../../../stochastic-policies-and-discounted-occupancy/stoch-value-mem-icc.md)

The higher-order variance estimate is the one in the proof of Lemma 1, with the successive standard deviations as rewards (arXiv version, Appendix B.1, Lemma 11 and (69)-(80)).

## Sources

- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §2, (1)-(3), and §4.1, Lemma 1, (13)-(16), pp. 6-7.
- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §§2.1 and 6.1-6.2, in particular Lemma 1, (30)-(33), p. 212.
- G. Li, Y. Wei, Y. Chi and Y. Chen, *Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*, [arXiv:2005.12900v8](https://arxiv.org/pdf/2005.12900v8) (2023), supplementary proof details only, Appendix B.1, (69)-(85), pp. 24-28, including the bound (80).
