# Surrogate regret of UCBVI

Consider online learning in a stationary episodic Markov decision process with finite nonempty
state and action sets, unknown transition probabilities and known deterministic rewards in
$[0,1]$. Run upper confidence bound value iteration (UCBVI) for $K\ge 1$ episodes of length
$H\ge 1$. At stage $h\in\{1,\ldots,H\}$ of episode $i$, write $x_{i,h}$ for the state,
$V_{i,h}$ for the value estimate computed before that episode and $V_h^{\pi_i}$ for the true
expected return from stage $h$ through $H$ under the greedy policy $\pi_i$ played in it.

The surrogate regret through episode $k\in\{1,\ldots,K\}$ is

$$
\widetilde{\mathrm{Regret}}(k)=
\sum_{i=1}^k \bigl(V_{i,1}(x_{i,1})-V_1^{\pi_i}(x_{i,1})\bigr).
$$

Its version restricted to visits to state $x$ at stage $h$ is

$$
\widetilde{\mathrm{Regret}}(k,x,h)=
\sum_{i=1}^k \mathbf{1}\{x_{i,h}=x\}
\bigl(V_{i,h}(x)-V_h^{\pi_i}(x)\bigr).
$$

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](is-stationary.md)
- [Online episodic learning and regret](online-episodic-learning-and-regret.md)
- [Upper confidence bound value iteration (UCBVI)](upper-confidence-bound-value-iteration.md)
- [Value of a Markov policy in a tabular episodic MDP](value.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

None.

## Sources

- M. G. Azar, I. Osband and R. Munos, [*Minimax Regret Bounds for Reinforcement Learning*](https://proceedings.mlr.press/v70/azar17a/azar17a.pdf), ICML 2017, PMLR 70, §2, Assumption 1, §3, Algorithms 1 and 2, and §5.1 (surrogate regret).
- M. G. Azar, I. Osband and R. Munos, [*Minimax Regret Bounds for Reinforcement Learning*, supplementary material](https://proceedings.mlr.press/v70/azar17a/azar17a-supp.pdf), ICML 2017, PMLR 70, §B.2 (both sums).
