# One step of tabular TD(0)

Let $V$ be a table of real value estimates for the finitely many states of an episodic task. Its initial entries are arbitrary except for the terminal state, where the entry is zero. Fix a stationary policy $\pi$ whose action distribution in each nonterminal state has finite support, a constant step size $0 < \alpha \le 1$ and a discount $0 \le \gamma \le 1$. At step $t$ of an episode, an action drawn according to $\pi$ in a nonterminal state $S_t$ yields a real reward $R_{t+1}$ and a successor state $S_{t+1}$, which may be terminal.

The tabular one-step temporal-difference update, TD(0), replaces just the entry for $S_t$ by

$$
V(S_t) + \alpha\bigl(R_{t+1} + \gamma V(S_{t+1}) - V(S_t)\bigr),
$$

using the table before the update for both values.

## Depends on

- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), second edition, MIT Press, 2018, authors' 2020 PDF: §6.1, pp. 119–120, equation (6.2) and the tabular TD(0) algorithm (update, step size and initial values); §3.1, p. 48, equation (3.1), §§3.3–3.4, pp. 54–55 and 57, equations (3.8) and (3.11), and §3.5, p. 58 (transition, episode, discount and policy conventions).
