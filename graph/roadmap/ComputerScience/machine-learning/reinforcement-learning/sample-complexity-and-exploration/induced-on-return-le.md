# Returns in the known-state MDP are at most the true returns

Let $M$ be a Markov decision
process with finitely many states $X$ and actions, nonnegative rewards $r(x, a)$, and transition
probabilities $P(x, a, y) \ge 0$ with $\sum_y P(x, a, y) = 1$. Let $S \subseteq X$ and let $M_S$ be
the induced MDP on $S$ and an absorbing state $s_0$. Let $\pi$ be a history-dependent randomized
policy of $M$, and $\pi'$ one of $M_S$ that, after every history $(i_0, a_0, i_1, \dots, i_t)$
with all states in $S$, chooses its action with the law that $\pi$ uses after that history.

For a policy $\rho$ of a Markov decision process $N$ with rewards $r_N$, a state $i$, a real
number $\gamma$ and $T \in \mathbb{N}$, let $V^\rho_N(i, T)$ be the expectation of
$\sum_{k=0}^{T-1} \gamma^k r_N(i_k, a_k)$ over the histories $(i_0, a_0, i_1, \dots, a_{T-1}, i_T)$
with $i_0 = i$, drawn with the product of the action probabilities of $\rho$ and the transition
probabilities along them; and let $U^\rho_N(i, T)$ be $V^\rho_N(i, T) / T$ for $\gamma = 1$, the
$T$-step average return, with $0 / 0$ read as $0$. Then for every $i \in S$, every
$T \in \mathbb{N}$ and every $\gamma \ge 0$, $V^{\pi'}_{M_S}(i, T) \le V^\pi_M(i, T)$ and
$U^{\pi'}_{M_S}(i, T) \le U^\pi_M(i, T)$.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Lemma 7, with the returns of their Definition 4. Kearns and Singh state it for stationary deterministic policies, payoffs attached to states with means in $[0, R_{\max}]$, discount factors $0 \le \gamma < 1$ and $S$ the set of currently known states.
