# Local surrogate of the discounted return around a stochastic policy

Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
let $0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. For stochastic
policies $\pi$ and $\tilde\pi$, the local surrogate of the return of $\tilde\pi$ around
$\pi$ is

$$L_\pi(\tilde\pi) = \eta(\pi) + \sum_{s \in S} \rho_\pi(s) \sum_{a \in A} \tilde\pi(a \mid s)\,
A_\pi(s, a),$$

where $\eta(\pi) = \sum_{s_0 \in S} \mu(s_0) V_\pi(s_0)$ is the return of $\pi$
(`policyObjective`), $V_\pi$ its value (`stochValue`), $A_\pi = Q_\pi - V_\pi$ its advantage
(`advantage`) and $\rho_\pi$ its unnormalized discounted visitation frequency from $\mu$
(`visitationFrequency`). A reward $r(s)$ of the state alone is the case $r(s, a) = r(s)$ for every
action $a$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, equation (3), for a reward $r(s)$ of the state alone and an initial distribution $\rho_0$.
