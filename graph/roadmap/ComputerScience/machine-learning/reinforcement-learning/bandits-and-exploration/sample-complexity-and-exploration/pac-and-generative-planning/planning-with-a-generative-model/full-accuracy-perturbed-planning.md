# Full-accuracy sample and iteration bounds for perturbed planning

The sample and iteration bounds concern two different tasks: finding a near-optimal policy for the true MDP and recovering the perturbed empirical policy exactly. Let $M=(S,A,P,r,\gamma)$ be a discounted MDP with nonempty finite state and action sets $S,A$, transition kernel $P$, known rewards $r(s,a)\in[0,1]$ and $0<\gamma<1$. The planner takes $N\ge1$ independent generative samples per pair and chooses a deterministic stationary optimizer $\widehat\pi_p^\star$ for the empirical kernel with uniform reward perturbations of size $\xi>0$. Values $V^\pi$ and action values $Q^\pi$ below use the original rewards and true transitions. In $Q^\pi(s,a)$ the first action is $a$, followed by $\pi:S\to A$; $V^\star,Q^\star$ denote optimal values. Empirical Q-value iteration here uses the perturbed rewards in its Bellman updates and takes a greedy policy from the resulting action values.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Reward perturbation for empirical planning](reward-perturbed-empirical-mdp.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Greedy policy](../../../../../../heuristic-search-and-planning/value-iteration/greedy.md)
- [Sample bound for model-based Q-value iteration](model-based-q-value-iteration-sample-bound.md) (iteration definition only)

## Proof depends on

- [Value loss from planning with perturbed rewards](value-loss-from-perturbed-planning.md)
- [Action gap under uniform reward perturbations](action-gap-under-reward-perturbation.md)
- [Action values are $\gamma$-Lipschitz in the value estimate](../../../../../../heuristic-search-and-planning/value-iteration/abs-q-value-sub-le.md)
- [A greedy policy for the optimal value is optimal](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-greedy.md)

## Expansion

- Account for the dependence on the discount in the sample threshold from (48) through the step after (49) of the journal proof, uniformly up to $\varepsilon=1/(1-\gamma)$.
- Check the iteration count against the accuracy required in (50) for exact recovery by empirical Q-value iteration.
- Separate the fixed-exponent extension from the choice of exponent five.
- Identify a policy lower bound with the matching accuracy range, distinguishing it from the [Joint sample lower bound for optimal action values](joint-sample-lower-bound-for-optimal-action-values.md).

## Remarks

The source's claims beyond the statement above.

Li, Wei, Chi, Gu and Chen (NeurIPS, Theorem 1) give universal constants $c_0,c_1>0$ and take any $\delta>0$ and $0<\varepsilon\le 1/(1-\gamma)$. With $L=\log(|S||A|/((1-\gamma)\varepsilon\delta))$, their claimed conditions are

$$\xi=\frac{c_1(1-\gamma)\varepsilon}{|S|^5|A|^5},\qquad
N\ge\frac{c_0 L}{(1-\gamma)^3\varepsilon^2}.$$

They claim that with probability at least $1-\delta$, simultaneously for every $(s,a)\in S\times A$,

$$V^{\widehat\pi_p^\star}(s)\ge V^\star(s)-\varepsilon,\qquad
Q^{\widehat\pi_p^\star}(s,a)\ge Q^\star(s,a)-\gamma\varepsilon,$$

and that empirical Q-value iteration on the perturbed MDP recovers the policy exactly within $O(L/(1-\gamma))$ iterations. The probability guarantee is vacuous for $\delta\ge1$. Remark 1 allows any fixed exponent $\alpha\ge1$ in place of both fives. The discussion after (10) compares the rate with a minimax lower bound up to logarithmic factors and places the per-pair sample threshold at order $1/(1-\gamma)$ up to those factors. The logarithmic dependence over the full accuracy range remains to be justified here.

## Sources

- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §2, §3, Theorem 1, (6)-(10), Remarks 1 and 2 and the discussion after (10), p. 4; §4, Lemmas 1-4, pp. 6-9 (outline).
- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §§2.1 and 3.1-3.2, Theorem 1, (8)-(12), Remarks 2 and 3, pp. 208-209, and §6.3.4, (47)-(50), pp. 215-216.
