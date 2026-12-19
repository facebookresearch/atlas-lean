# Exponential separation between model-based and model-free exploration

Fix $\varepsilon,\delta\in(0,1]$. For $H=d+2$ with integer $d>2$, take the planted-path family $\mathcal M$ of $2^d\le 2^H$ deterministic factored Markov decision processes. They have the same reward law. The true process $M^\star$ belongs to $\mathcal M$.

A trajectory is one episode from the initial state. Write $v^\pi$ for the expected sum of its rewards under policy $\pi$, which may randomize at each context, and $v^\star$ for the optimal value from that state. The sum of rewards is at most $1$.

- **Model-based.** Given $\mathcal M$, a model-based algorithm (Algorithm 3 of Sun and coauthors) works for every $M^\star\in\mathcal M$: with probability at least $1-\delta$ it returns a policy $\hat\pi$ with $v^{\hat\pi}\ge v^\star-\varepsilon$ using at most a polynomial in $H$, $1/\varepsilon$ and $\log(1/\delta)$ trajectories.
- **Model-free.** Give the learner $\mathcal G=\mathrm{OP}(\mathcal M)$, including the true optimal action value and its greedy policy. This class holds one greedy policy per member of $\mathcal M$, chosen by a fixed tie rule that sees only the vector of action values, not every greedy policy. For every model-free algorithm using $\mathcal G$ with a trajectory budget $n(H)$ satisfying $n(H)/2^H\to 0$, for all sufficiently large $H$ there is an $M^\star\in\mathcal M$ on which its output $\hat\pi$ satisfies

    $$
    \Pr\!\left(v^{\hat\pi}<v^\star-\tfrac12\right)\ge\tfrac13.
    $$

The probabilities are over the learning run, including any random choices of the algorithm. The comparison is in trajectories, not running time.

## Depends on

- [Factored decision processes with a planted path](planted-path-family.md)
- [Model-free access through function profiles](model-free-access.md)
- [Optimal planning class](optimal-planning-class.md)
- [Model of a finite-horizon contextual decision process](../../contextual-decision-process.md)
- [Optimal action value of a model of a contextual decision process](../../opt-action-value.md)
- [Optimal policy of a model of a contextual decision process](../../is-optimal-policy.md)
- [Optimal value of a model of a contextual decision process](../../opt-value-2.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [The two planted-path families give identical profiles](identical-profiles.md)
- [Sample bound for known transition structure and reward](factored-transition-pac-bound.md)

## Remarks

The source's claims beyond the statement above. Sun and coauthors (§3 and Appendix C.3) stress that realizability of the dynamics and reward can be a stronger assumption than realizability of the optimal action value. A richer function class can reveal the state information hidden by these profiles, so the lower bound does not cover arbitrary representations.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §§2.1–2.2, §3, Theorem 2 and its discussion, §5.1 (computational considerations), Appendices C.2–C.3 and E, Algorithm 3.
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), §3, Theorem 2 and the discussion following it, and Appendix C.2.
