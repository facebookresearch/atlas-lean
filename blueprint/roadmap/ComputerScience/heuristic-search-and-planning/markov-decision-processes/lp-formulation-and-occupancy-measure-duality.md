# LP formulation and occupancy-measure duality

Let $(S, A, P, r, \gamma)$ be a finite discounted MDP: finite sets $S$ of states, which may be empty, and $A$ of actions, with $A$ nonempty; transition probabilities $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') = 1$ for every $s$ and $a$; real rewards $r(s, a)$; and $0 \le \gamma < 1$. Let $V^*$ be its optimal value, and let $w : S \to \mathbb{R}$
be a weighting with $w(s) > 0$ for every $s$. Consider the linear program

$$\text{minimize } \sum_s w(s) V(s) \quad \text{subject to} \quad V(s) \ge r(s,a) + \gamma \sum_{s'} P(s, a, s')\, V(s') \text{ for all } s, a,$$

and its dual

$$\text{maximize } \sum_{s,a} d(s,a)\, r(s,a) \quad \text{subject to} \quad d \ge 0, \quad \sum_a d(s',a) - \gamma \sum_{s,a} P(s, a, s')\, d(s,a) = w(s') \text{ for all } s'.$$

Then:

1. $V^*$ is feasible for the primal, and every other feasible $V$ has $\sum_s w(s) V^*(s) < \sum_s w(s) V(s)$, so $V^*$
   is the unique optimal solution of the primal;
2. the map $\pi \mapsto d^\pi_w/(1-\gamma)$ is a bijection from the stationary randomized policies, the matrices
   $\pi(s, a) \ge 0$ with $\sum_a \pi(s, a) = 1$ for every $s$, onto the dual feasible set, where $d^\pi_w$ is the
   [discounted state-action occupancy](../../machine-learning/reinforcement-learning/stochastic-policies-and-discounted-occupancy/occupancy.md)
   of $\pi$ from the initial weighting $w$; every dual feasible $d$ has $\sum_{a} d(s, a) \ge w(s) > 0$ for every $s$,
   and the inverse map sends $d$ to the policy $\pi(s, a) = d(s,a) / \sum_{a'} d(s,a')$;
3. the dual objective attains its maximum over the dual feasible set, and that maximum is $\sum_s w(s) V^*(s)$:
   strong duality holds with the same scaling on both sides.

## Sources

- A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  working draft. <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf> Background reference.
- J. Huang, *Recent progress on the complexity of solving Markov decision processes*, Cornell ORIE
  survey write-up, Section 1.3.5 (the primal and dual linear programs, with all-ones weights).
  <https://people.orie.cornell.edu/jh2543/prelimWriteup.pdf>
