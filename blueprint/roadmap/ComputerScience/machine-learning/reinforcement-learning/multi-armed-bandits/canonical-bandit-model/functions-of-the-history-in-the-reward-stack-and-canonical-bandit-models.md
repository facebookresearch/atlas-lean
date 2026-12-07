# Functions of the history in the reward-stack and canonical bandit models

Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with $k$ arms and reward distributions on $\mathbb{R}$, let $\pi$ be a
policy, given by probability kernels from the histories of the earlier rounds to the arms, and fix a horizon $n \ge 0$.
Every measurable function of the history $(A_1, X_1, \dots, A_n, X_n)$, with values in any measurable space, has the same
law in the reward-stack model of $\nu$ and $\pi$ as under the canonical law $\mathbb{P}_{\nu\pi}$. In particular, for
every arm $i$, the pull count $T_i(n)$, the number of rounds $t \le n$ with $A_t = i$, has the same law in the two
models.

In the formal statement, the law of a function $f$ of the history is the push-forward of a probability measure: in the
reward-stack model, a probability measure on the pairs $p$ of the stacks and the history, it is the push-forward under
$p \mapsto f(p_2)$, and under the canonical law it is the push-forward under $f$. Arms are counted from $0$: the arm $i$
is stored as $i - 1$.

## Proof

The law of a measurable function $f$ of the history is the image under $f$ of the law of the history, and the history
has the same law in the two models.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.6, p. 65, last paragraph before "Infinite Horizon": the regret and any other quantity that depends only on the law of $(A_1, X_1, \dots, A_n, X_n)$ are the same in the canonical, random-table and reward-stack models, since that law is the same for all of them (Exercise 4.4); Proposition 4.8 (any two probability spaces satisfying conditions (a) and (b) give the same law of the history); Section 36.2, p. 463 (the reward-stack model used with the randomized Algorithm 24, follow-the-perturbed-leader, of which Thompson sampling is an instance). <https://tor-lattimore.com/downloads/book/book.pdf>
