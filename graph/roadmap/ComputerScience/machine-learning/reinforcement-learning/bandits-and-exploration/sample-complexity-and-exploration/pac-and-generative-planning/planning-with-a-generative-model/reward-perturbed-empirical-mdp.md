# Reward perturbation for empirical planning

Let $M=(S,A,P,r,\gamma)$ be an infinite-horizon discounted Markov decision process (MDP) with nonempty finite state and action sets, transition probabilities $P(\cdot\mid s,a)$, known rewards $r(s,a)\in[0,1]$ and $0<\gamma<1$. Draw $N\ge 1$ independent next states at each pair $(s,a)$ from its transition law, independently across pairs. The empirical kernel $\widehat P$ uses their relative frequencies. This takes $N|S||A|$ calls to the generative model.

For $\xi>0$, draw one real variable $\zeta(s,a)$ per pair, independently of one another and of the transition samples. Each has the uniform law on $(0,\xi)$, that is, normalized Lebesgue measure on that interval. Set

$$r_p(s,a)=r(s,a)+\zeta(s,a),\qquad
M_p=(S,A,P,r_p,\gamma),\qquad
\widehat M_p=(S,A,\widehat P,r_p,\gamma).$$

The perturbed planner returns an optimal deterministic stationary policy $\widehat\pi_p^\star:S\to A$ of $\widehat M_p$: it maximizes the expected discounted return $\widehat V_p^\pi(s)$ from every state $s$ over policies $\pi:S\to A$. The reward draws are made once for planning, not at each step of a trajectory.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Lebesgue measure on the real line](../../../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

None.

## Sources

- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §2, (1) and (3), and §3, (6) and (7) with footnote 2, pp. 2-4.
- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §2.1, (1)-(3), p. 206, §3.1, Algorithm 1, (8)-(9), p. 208, and §6.3.3, (45), p. 215.
