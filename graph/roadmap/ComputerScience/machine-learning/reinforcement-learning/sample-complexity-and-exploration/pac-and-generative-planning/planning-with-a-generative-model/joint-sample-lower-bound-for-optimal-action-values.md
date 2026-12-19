# Joint sample lower bound for optimal action values

The target is a lower bound on the total number $T$ of observed transitions for estimating all optimal action values to a given accuracy. For a finite discounted MDP with deterministic rewards in $[0,1]$, write $N$ for the number of available state-action pairs and $\beta=1/(1-\gamma)$ for discount $0\le\gamma<1$. In the common-action setting with state set $X$ and action set $A$, $N=|X||A|$.

Azar, Munos and Kappen's Theorem 3 asserts that there are positive constants $\varepsilon_0,\delta_0,c_1,c_2$ and a class $\mathcal M$ of such MDPs for which, for all $0<\varepsilon<\varepsilon_0$ and $0<\delta<\delta_0$, every $(\varepsilon,\delta)$-correct algorithm on $\mathcal M$ needs

$$
T\ge\frac{\beta^3N}{c_1\varepsilon^2}\log\frac{N}{c_2\delta}.
$$

Here $\log$ is the natural logarithm. The authors include both generative sampling and online interaction. Their §4.2 uses $N=3KL$ with $K,L$ positive integers and $0.4\le\gamma<1$, and gives $c_1=8100$ and $c_2=72$. The step from a single pair to simultaneous estimation in Lemma 18 remains to be justified.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Q-value of an action](../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [PAC correctness for optimal action values](pac-correctness-for-optimal-action-values.md)

## Proof depends on

- [Three-layer MDPs with self-loops](three-layer-mdps-with-self-loops.md)
- [Optimal action values in three-layer MDPs](optimal-action-values-in-three-layer-mdps.md)
- [Action-value separation under a self-loop perturbation](action-value-separation-under-a-self-loop-perturbation.md)
- [Likelihood ratio for self-loop samples](likelihood-ratio-for-self-loop-samples.md)

## Remarks

The source's claims beyond the statement above. Azar, Munos and Kappen (abstract, p. 325, and Theorem 1, pp. 330–331) compare the proposed rate with the [Sample bound for model-based Q-value iteration](../model-based-q-value-iteration-sample-bound.md): the two rates agree up to constant factors for small $\varepsilon$ and $\delta$.

## Expansion

- Verify the one-pair testing bound (32) from Lemmas 16 and 17 for $p=(4\gamma-1)/(3\gamma)$, including the endpoint $\gamma=0.4$ and the small-accuracy condition $\alpha\le (1-p)/2$ on the self-loop perturbation.
- Identify a family and an argument that justify the joint failure bound (33) for arbitrary sample allocations, accounting for what observations on one branch reveal about other branches.
- Establish the stated budget with uniform constants and clarify whether the class can be fixed before choosing the accuracy.
- Check the wider accuracy range $\varepsilon=O(1/(1-\gamma))$ suggested by Li, Wei, Chi, Gu and Chen.

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, Assumption 1 (p. 328), Definition 1, Theorem 3 and the following paragraph (p. 331) for the claim and sampling regimes; §4.2, Figure 1 and Lemmas 16–18 (pp. 342–347) for the proposed construction, ranges and constants.
- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [*Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*](https://proceedings.neurips.cc/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *Advances in Neural Information Processing Systems* 33 (2020), §3, second paragraph after (10) on p. 4 and reference [2] on p. 10, for the observation about the accuracy range.
