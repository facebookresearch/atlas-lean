# PAC correctness for optimal action values

Let $\mathcal M=\{M_1,\ldots,M_m\}$ be a nonempty finite class of discounted Markov decision processes that share a finite nonempty state set, a finite nonempty set $Z$ of available state-action pairs and a discount $0\le\gamma<1$. Each $M\in\mathcal M$ has its own transition probabilities and deterministic rewards in $[0,1]$. For $M\in\mathcal M$, let $Q_M^*(x,a)$ be the supremum of the expected discounted return starting at $x$, taking $a$ and then following a deterministic stationary policy, over all such policies. A reward at time $j\ge 0$ has weight $\gamma^j$.

An algorithm $\mathcal A$ outputs an estimate $Q^{\mathcal A}:Z\to\mathbb R$ from transition samples. For accuracy $\varepsilon>0$ and failure probability $0<\delta<1$, the probably approximately correct (PAC) requirement, or **$(\varepsilon,\delta)$-correctness** on $\mathcal M$, is that for each $M\in\mathcal M$,

$$
\Pr_M\!\left(\max_{z\in Z}|Q^{\mathcal A}(z)-Q_M^*(z)|\le\varepsilon\right)\ge 1-\delta.
$$

Here $\Pr_M$ is the law of the experiment with $M$. The accuracy event is simultaneous over pairs, not a separate probability guarantee for each pair.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

None.

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, §2, Assumption 1 and footnote 3 (pp. 327–329) for the process, return and norm; Definition 1 (p. 331) for correctness and §4.2 (p. 343) for the sample-based output.
- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [*Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*](https://proceedings.neurips.cc/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *Advances in Neural Information Processing Systems* 33 (2020), §2, equations (1) and (2) (p. 3) for the initial action and discount convention.
