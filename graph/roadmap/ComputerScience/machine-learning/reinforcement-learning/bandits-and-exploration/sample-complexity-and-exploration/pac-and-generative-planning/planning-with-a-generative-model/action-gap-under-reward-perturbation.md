# Action gap under uniform reward perturbations

Let $S,A$ be nonempty finite state and action sets, $0<\gamma<1$ the discount and $P$ a transition kernel. Add independent uniform perturbations on $(0,\xi)$, $\xi>0$, to known rewards in $[0,1]$, independently of the generative samples. Use either the true kernel $P$ or the empirical kernel from $N\ge1$ independent samples per state-action pair. In the chosen MDP with perturbed rewards, let $\pi^\star$ be an optimal deterministic stationary policy and let $Q^\star(s,a)$ be the value of taking $a$ first in $s$ and acting optimally thereafter.

For each choice of kernel separately and each $\delta>0$, with probability at least $1-\delta$,

$$Q^\star(s,\pi^\star(s))-Q^\star(s,a)>\frac{\xi\delta(1-\gamma)}{3|S||A|^2}$$

for every $s\in S$ and every $a\ne\pi^\star(s)$ in $A$. With one action there is no comparison to make.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Reward perturbation for empirical planning](reward-perturbed-empirical-mdp.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)

## Proof depends on

- [The optimal value solves the Bellman optimality equation](../../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)
- [Action values are monotone in the value estimate](../../../../../../heuristic-search-and-planning/value-iteration/q-value-mono.md)
- [The value is monotone in the reward](../../../../stochastic-policies-and-discounted-occupancy/mrp-value-mono.md)
- [Lebesgue measure on the real line](../../../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Sources

- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §§2.1, 3.1 and 6.3.3, Lemma 6, (45)-(46), p. 215 (the bound stated here).
- G. Li, Y. Wei, Y. Chi and Y. Chen, *Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*, [arXiv:2005.12900v8](https://arxiv.org/pdf/2005.12900v8) (2023), supplementary proof details only, Appendix B.5, (95)-(105), especially Step 3 on p. 32.
- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §4.2, Lemma 4, (24), p. 9 (the conference bound has $4$ in place of $3$).
