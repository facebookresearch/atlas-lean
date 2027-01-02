# A stochastic game and its induced game agree until an unknown entry is played

Let $M$ be a [fixed-sum stochastic game](fixed-sum-stochastic-game.md) with rewards in $[0, R_{\max}]$, let $L$ be a set of entries and $M_L$ the
[induced game](induced-game-of-unknown-entries.md). Let $\pi$ and $\rho$ be policies of the agent and of the adversary in $M$, extended in an arbitrary way to the histories of $M_L$ that visit the
added state $G_0$; the other histories of $M_L$ are histories of $M$. Let $s$ be a state of $M$, $T \ge 1$, and let $q$ be the probability that an entry of $L$ is played at one of the first $T$ steps when $\pi$ and
$\rho$ play $M$ from $s$. Then $q$ is also this probability in $M_L$, and

$$
U_M(s, \pi, \rho, T) \le U_{M_L}(s, \pi, \rho, T) \le U_M(s, \pi, \rho, T) + R_{\max}\, q .
$$

## Depends on

- [Fixed-sum stochastic game](fixed-sum-stochastic-game.md)
- [Induced game of unknown entries](induced-game-of-unknown-entries.md)

## Proof depends on

None.

## Expansion

A good expansion states the equality of the laws of the first $T$ steps on the event that no entry of $L$ is played as a separate statement.

## Sources

- The result is derived here.
