# Planning error under an empirical action gap

In a discounted MDP with nonempty finite state and action sets $S,A$, transition kernel $P$, known rewards in $[0,1]$ and discount $0<\gamma<1$, sample $N\ge1$ independent next states for each pair from the generative model. Let $\widehat\pi^\star:S\to A$ be an optimal deterministic stationary policy in the empirical MDP. Write $V^\pi,\widehat V^\pi$ for true and empirical policy values, $V^\star$ for the true optimal value, and $\widehat Q^\star(s,a)$ for the empirical return from taking $a$ in $s$ and then acting optimally.

Let $0<\omega<1$ and $\delta>0$. Suppose that with probability at least $1-\delta$,

$$\widehat Q^\star(s,\widehat\pi^\star(s))-\widehat Q^\star(s,a)\ge\omega
\qquad(s\in S,\ a\in A,\ a\ne\widehat\pi^\star(s)).$$

The condition is empty for a single action. There is a universal $c>0$ such that if

$$N\ge\frac{c}{1-\gamma}\log\left(\frac{|S||A|}{(1-\gamma)\delta\omega}\right),$$

then, with probability at least $1-3\delta$, both bounds below hold for all $s\in S$:

$$\begin{aligned}
|\widehat V^{\widehat\pi^\star}(s)-V^{\widehat\pi^\star}(s)|&\le 6B,\\
V^\star(s)-V^{\widehat\pi^\star}(s)&\le 12B,\\
B&=\sqrt{\frac{2\log(32|S||A|/((1-\gamma)^3\omega\delta))}{N(1-\gamma)^3}}.
\end{aligned}$$

For $3\delta\ge1$ the probability conclusion is vacuous; the formula for $B$ is needed only for $3\delta<1$.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)

## Proof depends on

- [Empirical value error for a fixed policy](fixed-policy-empirical-value-error.md)
- [Bernstein's inequality](../../../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [No deterministic policy beats the optimal value](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-le-optimal-value.md)
- [The optimal value solves the Bellman optimality equation](../../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)
- [A greedy policy for the optimal value is optimal](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-greedy.md)

The other prerequisites are the evaluation bound under Bernstein conditions and the representation of the empirical policy by an auxiliary MDP with one absorbing state-action pair (journal version, Lemmas 2 and 4).

## Sources

- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §2.1 and §6.3, (34)-(44), especially Lemma 5 on p. 215.
- G. Li, Y. Wei, Y. Chi and Y. Chen, *Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*, [arXiv:2005.12900v8](https://arxiv.org/pdf/2005.12900v8) (2023), supplementary proof details only, Appendices B.3-B.4, (88)-(94), pp. 29-30.
- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §4.1, (17)-(18), and §4.2, Lemmas 2 and 3, (19)-(23), pp. 7-9 (proof outline).
