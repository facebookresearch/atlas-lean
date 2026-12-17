# Concentrability coefficient over admissible distributions

The concentrability coefficient of a batch data distribution $\mu$ over state-action pairs is the supremum of the ratios $\nu(s,a)/\mu(s,a)$ over all pairs $(s,a)$ and all distributions $\nu$ that some policy induces at some time step; when it is a finite $C$, data drawn from $\mu$ covers every policy's state-action distribution up to the factor $C$.

**Setting.** An MDP $M=(S,A,P,R)$ has a finite state set $S$, a finite nonempty action set $A$, a transition function $P:S\times A\to\Delta(S)$ and a real reward function $R$ on $S\times A$, which the coefficient does not use; every action is available in every state, and $\eta_1$ is an initial state distribution. A trajectory from $\eta_1$ under a policy $\pi$ is $s_0\sim\eta_1$, $a_0\sim\pi$, $s_1\sim P(s_0,a_0)$, and so on, at time steps $t=0,1,2,\ldots$. The batch data distribution is a probability distribution $\mu$ on $S\times A$.

**Admissible distributions (Chen and Jiang, Definition 1).** A distribution $\nu\in\Delta(S\times A)$ is admissible in $M$ if there are a time step $t$ and a policy $\pi$, possibly non-stationary and stochastic, such that

$$
\nu(s,a)=\Pr\big[s_t=s,\ a_t=a\ \big|\ s_0\sim\eta_1,\ \pi\big]\quad\text{for all }(s,a).
$$

**Concentrability coefficient (Chen and Jiang, Assumption 1).** The data distribution $\mu$ satisfies concentrability with constant $C<\infty$ if

$$
\frac{\nu(s,a)}{\mu(s,a)}\le C\quad\text{for every admissible }\nu\text{ and every }(s,a)\in S\times A,
$$

The source does not discuss pairs with $\mu(s,a)=0$; read the ratio there as $0$ when $\nu(s,a)=0$ and as $+\infty$ otherwise, as for Munos's coefficients. The concentrability coefficient of $\mu$ is the smallest such $C$, the supremum of these ratios, an extended nonnegative real.

## Related topics

- [Sample-complexity bounds for fitted Q-iteration](fitted-q-iteration-error-bound.md)
- [Transition concentration coefficient](../greedy-policies-of-approximate-values/transition-concentration-coefficient.md), Munos's one-step coefficient
- [The future distribution coefficient](../greedy-policies-of-approximate-values/the-future-distribution-coefficient.md), Munos's $m$-step coefficient
- [Single-policy concentrability coefficient](single-policy-concentrability.md), the version with one comparator policy

## Sources

- J. Chen and N. Jiang, *Information-Theoretic Considerations in Batch Reinforcement Learning*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97:1042–1051 (2019). [arXiv:1905.00360v1](https://arxiv.org/abs/1905.00360v1), §2.1–§2.2 (setting), §3.2, Definition 1 and Assumption 1; Appendix C, Lemma 12.
- R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384), §5.1, Definition 5.1, for comparison.
