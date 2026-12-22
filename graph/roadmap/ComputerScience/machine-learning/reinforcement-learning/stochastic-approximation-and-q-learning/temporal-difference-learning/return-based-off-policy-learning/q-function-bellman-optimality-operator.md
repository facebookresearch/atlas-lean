# Q-function Bellman optimality operator

Let $M$ be a Markov decision process with a finite set
of states $S$, a finite nonempty set of actions $A$, and rewards $r(s, a)$ and transition values
$p(s, a, s')$ in a field $K$ equipped with an arbitrary linear order, and let $\gamma \in K$. The
Q-form Bellman optimality operator $T$ sends an action-value estimate $Q : S \times A \to K$ to
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s' \in S} p(s, a, s') \max_{b \in A} Q(s', b)$.

The transition values need not be nonnegative or sum to $1$. When $K = \mathbb{R}$ with its usual
order and the transition rows are stochastic, this is the conditional mean of the Q-learning update
target.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare work with a finite state space $\mathcal X$, a finite action space $\mathcal A$, a discount factor $\gamma \in [0, 1)$, transition probabilities $P(\cdot \mid x, a)$ on $\mathcal X$ and rewards $r(x, a) \in [-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$ (Section 1, p. 2 (not read; unverified)). They define the operator as a maximum over policies, $\mathcal T Q = r + \gamma \max_\pi P^\pi Q$ (equation (2), p. 2 (not read; unverified)); this form, with the maximum taken at each state–action pair, is on [The Bellman optimality operator dominates the Bellman operators of policies](../q-bellman-eq-max-stoch-qbellman.md). In that setting they also claim the fixed-point characterization of $Q^*$ stated on [The optimal action value is the unique fixed point of the Q-function optimality operator](optimal-action-value-fixed-point.md) (p. 2 (not read; unverified)). The source states this without proof, citing Puterman (1994) (not read; unverified).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2) (p. 2) (not read; unverified).
