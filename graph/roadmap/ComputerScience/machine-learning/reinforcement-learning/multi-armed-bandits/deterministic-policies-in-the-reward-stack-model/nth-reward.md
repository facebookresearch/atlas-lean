# Rewards of an arm read off a history

Let $k$ and $t$ be natural numbers, let
$h = ((a_1, y_1), \dots, (a_t, y_t))$ be a history of $t$ rounds of a $k$-armed bandit, with
arms $a_v \in \{0, \dots, k - 1\}$ and real rewards $y_v$, let $i$ be an arm and let $m \ge 0$.
The value $r_m(i, h)$ is the reward $y_v$ of the round $v$ that is the $(m + 1)$-th round of $h$
in which arm $i$ is played, and $0$ if arm $i$ is played at most $m$ times in $h$.

In Lean, rounds are counted from `0`: the coordinate `u : Fin t` of `h` holds round $u + 1$, and
it is the $(m + 1)$-th round in which arm `i` is played when `(h u).1 = i` and arm `i` is played
$m$ times in the rounds before it.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, Section 2, p. 362 (writes the reward of time $t$ as $X_t = X_{A_t, N_{A_t}(t)}$, the $N_{A_t}(t)$-th reward of the action $A_t$ chosen at time $t$, where $N_a(t)$ is the number of times action $a$ is chosen up to time $t$); the source does not define the value $0$ for a missing reward. The publisher's copy, the version read: <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
