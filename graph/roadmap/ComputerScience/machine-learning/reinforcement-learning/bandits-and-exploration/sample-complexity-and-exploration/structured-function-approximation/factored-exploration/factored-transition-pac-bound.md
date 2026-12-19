# Sample bound for known transition structure and reward

Consider a finite-horizon Markov decision process with $H\ge 1$ steps, $K\ge 1$ actions and states $(h,x)$ at step $h$, where $x$ has $d\ge 1$ coordinates in a finite nonempty alphabet $\mathcal O$. Rewards lie in $[0,1]$. Under every dynamics of the class below, from every state at every step and under every policy, the rewards still to come sum to at most $1$ almost surely; this bounds the continuation values of every candidate model at the states the true process visits. The reward law and the parent sets $S_i\subseteq\{1,\ldots,d\}$ are known. Given $x$ and action $a$, the next vector $y$ has conditional law

$$
P_h(y\mid x,a)=\prod_{i=1}^d P_h^{(i)}(y_i\mid x[S_i],a),
\qquad L=HK\sum_{i=1}^d |\mathcal O|^{1+|S_i|},
$$

where $x[S_i]$ is the tuple of parent coordinates and $L$ counts the transition table entries. The class consists of all such dynamics with the given reward and common initial law, including the true dynamics.

For $\varepsilon\in(0,1]$ and $\delta\in(0,1/2]$, the factored version of optimistic model elimination (Algorithm 3, with the parameters of Theorem 20) returns, with probability at least $1-\delta$, a policy whose expected total reward from the initial law is within $\varepsilon$ of optimal, using at most

$$
\widetilde O\!\left(\frac{d^2 L^3 H K^2\log(1/\delta)}{\varepsilon^2}\right)
$$

trajectories. The notation suppresses logarithmic factors.

## Depends on

- [Model of a finite-horizon contextual decision process](../../contextual-decision-process.md)
- [Optimal policy of a model of a contextual decision process](../../is-optimal-policy.md)
- [Optimal action value of a model of a contextual decision process](../../opt-action-value.md)
- [Optimal value of a model of a contextual decision process](../../opt-value-2.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Average Bellman error in a contextual decision process](../../avg-bellman-error.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Background

- [Witness rank of a class of models of a contextual decision process](../../witness-rank.md): the finite-class criterion with the policy-action misfit, which Appendix E.2 adapts.

## Expansion

- Specify Algorithm 3 with the sample sizes and elimination threshold of Theorem 20, using a uniform action at the selected step and the unweighted estimate in Eq. (19).
- Give the uniform concentration bound over the transition tables from Appendix E.1.
- Describe the test functions in Eq. (18) and the resulting expected sum of per-coordinate total variation distances, using the full sum of absolute differences.
- State the factorization and Bellman-domination result that the proof needs for the uniform-action misfit, the unweighted estimate and a possibly infinite class (Appendix E.2). The counted witness rank result assumes a finite class and the policy-action misfit, so it does not supply this step.
- Establish the witness rank bound $L/(H|\mathcal O|)$ with Bellman error scaled by $1/K$ for the uniform-action misfit of Eq. (7), not the ordinary policy-action misfit.
- Derive the trajectory bound from these estimates and the round count in Appendix E.3.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §§2.1–2.2, Eq. (1), §5.1, Algorithm 1, §6, Theorem 8 and Eq. (7), and Appendix E, Algorithm 3, Eqs. (18)–(19), Theorem 20 and §§E.1–E.3.
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), §6, Theorem 8 and Eq. (7), and Appendix E, Theorem 20.
