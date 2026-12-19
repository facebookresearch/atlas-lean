# Joint sample lower bound for optimal action values

The target is a lower bound on the number $T$ of generative-model queries needed to estimate all optimal action values to a given accuracy. For a finite discounted MDP with deterministic rewards in $[0,1]$, write $N$ for the number of available state-action pairs and $\beta=1/(1-\gamma)$ for discount $0\le\gamma<1$. In the common-action setting with state set $X$ and action set $A$, $N=|X||A|$.

The learner knows the class, the available pairs and the rewards. Each query names an available pair $z$ and returns a next state drawn from the transition law at $z$, using fresh independent randomness conditional on the previous history and the selected pair; the learner may choose each query from the answers so far and then outputs an estimate $Q^{\mathcal A}$. The budget $T$ is a worst-case cap: the learner makes at most $T$ queries on every run and under every member of the class.

The target asserts absolute positive constants $\varepsilon_0,\delta_0,c_1,c_2$ such that for every $0.4\le\gamma<1$, every $N=3KL$ with $K,L$ positive integers, all $0<\varepsilon<\varepsilon_0$ and all $0<\delta<\min(1,\delta_0)$ there is a finite class $\mathcal M_\varepsilon$ of such MDPs with $N$ available pairs and discount $\gamma$, which may depend on $\varepsilon$, for which every $(\varepsilon,\delta)$-correct learner on $\mathcal M_\varepsilon$ with cap $T$ has

$$
T\ge\frac{\beta^3N}{c_1\varepsilon^2}\log\frac{N}{c_2\delta}.
$$

Here $\log$ is the natural logarithm. Azar, Munos and Kappen's Theorem 3 states this rate with one class chosen before $\varepsilon$ and $\delta$, for generative sampling and online interaction alike. The ranges of $\gamma$ and $N$ are those of their §4.2, which gives $c_1=8100$ and $c_2=72$.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Generative model of an MDP](generative-model-of-an-mdp.md)
- [PAC correctness for optimal action values](pac-correctness-for-optimal-action-values.md)

## Proof depends on

None.

## Background

The two-point calculation for one pair, which does not by itself give the joint rate:

- [Three-layer MDPs with self-loops](three-layer-mdps-with-self-loops.md)
- [Optimal action values in three-layer MDPs](optimal-action-values-in-three-layer-mdps.md)
- [Action-value separation under a self-loop perturbation](action-value-separation-under-a-self-loop-perturbation.md)
- [Likelihood ratio for self-loop samples](likelihood-ratio-for-self-loop-samples.md)

## Remarks

The source's claims beyond the statement above. Azar, Munos and Kappen (abstract, p. 325, and Theorem 1, pp. 330–331) compare the proposed rate with the [Sample bound for model-based Q-value iteration](model-based-q-value-iteration-sample-bound.md): the two rates agree up to constant factors for small $\varepsilon$ and $\delta$.

## Expansion

- Give a valid Bernoulli testing lower bound for one pair: distinguishing self-loop probabilities $p$ and $p+\alpha$ from the samples at $y_z$, with $p=(4\gamma-1)/(3\gamma)$, the endpoint $\gamma=0.4$ and the condition $\alpha\le(1-p)/2$. The likelihood ratio identity alone does not give this bound, and the tail estimate in Lemma 16 is to be checked or replaced; record the one-pair bound (32) on its own page.
- Record a separate joint argument with a family that supports it. In the two alternatives of §4.2 one self-loop probability is shared by every branch, so samples at any branch carry information about every branch. Combining one-pair bounds as in (33) needs a family with independent parameters on different branches, or another argument, valid for arbitrary adaptive allocations of the $T$ queries.
- Keep a finite family dependent on $\varepsilon$: a fixed finite class can be identified at fixed confidence with a number of queries that does not grow as $\varepsilon\to 0$, so it cannot force a factor $\varepsilon^{-2}$.
- Establish the stated budget with uniform constants.
- Check the wider accuracy range $\varepsilon=O(1/(1-\gamma))$ suggested by Li, Wei, Chi, Gu and Chen.

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, Assumption 1 (p. 328), Definition 1, Theorem 3 and the following paragraph (p. 331) for the claim and sampling regimes; §4.2, Figure 1 and Lemmas 16–18 (pp. 342–347) for the proposed construction, ranges and constants.
- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [*Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*](https://proceedings.neurips.cc/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *Advances in Neural Information Processing Systems* 33 (2020), §3, second paragraph after (10) on p. 4 and reference [2] on p. 10, for the observation about the accuracy range.
