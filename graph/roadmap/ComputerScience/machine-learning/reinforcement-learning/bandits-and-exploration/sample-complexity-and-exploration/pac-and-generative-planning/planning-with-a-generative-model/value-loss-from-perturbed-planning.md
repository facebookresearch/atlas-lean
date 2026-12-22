# Value loss from planning with perturbed rewards

Let $M=(S,A,P,r,\gamma)$ be a discounted MDP with nonempty finite state and action sets $S,A$, transition kernel $P$, known rewards $r(s,a)\in[0,1]$ and discount $0<\gamma<1$. Form the empirical kernel from $N\ge1$ independent generative samples per state-action pair. For $0<\varepsilon\le 1/(1-\gamma)$ and $0<\delta<1$, set

$$\xi=\frac{(1-\gamma)\varepsilon}{3|S|^5|A|^5},\qquad
\omega=\frac{\xi\delta(1-\gamma)}{3|S||A|^2}.$$

Use the same independent uniform reward perturbations of size $\xi$ in the true and empirical MDPs. Let $\pi_p^\star$ and $\widehat\pi_p^\star$ be optimal deterministic stationary policies in these two perturbed MDPs, respectively. Write $V_p^\pi$ for the value of $\pi$ under $P$ with perturbed rewards, and $V^\pi,V^\star$ for its value and the optimal value under $P$ with original rewards.

Assume that the number of samples per pair satisfies

$$N\ge\frac{c}{1-\gamma}\log\left(\frac{|S||A|}{(1-\gamma)\delta\omega}\right)$$

for a sufficiently large universal constant $c>0$. Set

$$D=12\sqrt{\frac{2\log(96|S|^2|A|^3/((1-\gamma)^4\xi\delta^2))}{N(1-\gamma)^3}}.$$

With probability at least $1-3\delta$ over the transitions and reward draws, the following hold for every $s\in S$:

$$\begin{aligned}
|V_p^{\pi_p^\star}(s)-V_p^{\widehat\pi_p^\star}(s)|&\le D,\\
V^\star(s)-V^{\widehat\pi_p^\star}(s)&\le \frac{2\xi}{1-\gamma}+D.
\end{aligned}$$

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

## Proof depends on

- [Action gap under uniform reward perturbations](action-gap-under-reward-perturbation.md)
- [Planning error under an empirical action gap](empirical-planning-under-action-separation.md)
- [A policy's value satisfies its Bellman equation](../../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md)
- [The Abel resolvent of a stochastic matrix is stochastic](../../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/smul-inv-one-sub-smul-mem-row-stochastic.md)
- [No deterministic policy beats the optimal value](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-le-optimal-value.md)

## Sources

- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §2.1, §3.1, Algorithm 1, §6.3.2.4, Lemma 5 (sample condition), and §6.3.4, (47)-(49), the value bound and choice of perturbation following (49), pp. 215-216.
- G. Li, Y. Wei, Y. Chi and Y. Chen, *Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*, [arXiv:2005.12900v8](https://arxiv.org/pdf/2005.12900v8) (2023), supplementary proof details only, §6.3.4, pp. 17-18, and Appendix B.4, (92)-(94).
