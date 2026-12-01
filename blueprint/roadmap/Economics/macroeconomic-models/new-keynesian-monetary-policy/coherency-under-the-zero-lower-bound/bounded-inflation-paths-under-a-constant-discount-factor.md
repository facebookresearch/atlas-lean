# Bounded inflation paths under a constant discount factor

In the [Euler-equation economy with a zero lower bound on the policy rate](euler-equation-economy-with-a-zero-lower-bound-on-the-policy-rate.md),
suppose $\psi > 1$ and $M_t = r^{-1}$ for every $t$, and let $(\pi_t)_{t \ge 0}$ be a deterministic sequence of positive reals with
$\pi_{t+1} = r^{-1}\max\{1, r\pi^*(\pi_t/\pi^*)^{\psi}\}$ for all $t \ge 0$.

1. If $r\pi^* < 1$, then $\pi_t \to \infty$; in particular no such sequence is bounded.
2. If $r\pi^* \ge 1$, the sequence is bounded if and only if $\pi_0 \le \pi^*$; in that case $\pi_t \le \pi^*$ for all $t \ge 0$ and
   $\pi_t \ge r^{-1}$ for all $t \ge 1$. If $\pi_0 > \pi^*$, then $\pi_t \to \infty$.

Consequently the model with a constant discount factor has a bounded fundamental solution if and only if $r^{-1} \le \pi^*$,
and then it has infinitely many (one for each $\pi_0 \in (0, \pi^*]$), so it is coherent but not complete.

*Proof.* Put $\hat\pi_t = \log(\pi_t/\pi^*)$ and $c = -\log(r\pi^*)$, so that $\hat\pi_{t+1} = \max\{c, \psi\hat\pi_t\}$ for all $t$.
If $\hat\pi_s > 0$ for some $s$, then $\hat\pi_{s+k} \ge \psi^k\hat\pi_s$ for all $k \ge 0$ by induction, since
$\hat\pi_{s+k+1} \ge \psi\hat\pi_{s+k}$; as $\psi > 1$, $\psi^k\hat\pi_s \to \infty$, hence $\pi_t \to \infty$.

1. If $r\pi^* < 1$ then $c > 0$ and $\hat\pi_1 \ge c > 0$, so $\pi_t \to \infty$.
2. If $r\pi^* \ge 1$ then $c \le 0$. When $\hat\pi_0 > 0$ the sequence tends to infinity. When $\hat\pi_0 \le 0$, induction gives
   $\hat\pi_t \le 0$ for all $t$: if $\hat\pi_t \le 0$ then $\psi\hat\pi_t \le 0$ and $c \le 0$, so $\hat\pi_{t+1} \le 0$. Thus
   $\pi_t \le \pi^*$ for all $t$, and $\hat\pi_{t+1} \ge c$ gives $\pi_{t+1} \ge \pi^* e^{c} = r^{-1}$.

For the consequence: with $M_t$ constant a fundamental solution is such a deterministic sequence, and conversely each such
sequence is a solution, since the equation of the model then reduces to the recursion above. By part 1 there is no bounded
one when $r^{-1} > \pi^*$; by part 2 every $\pi_0 \in (0, \pi^*]$ starts a bounded one when $r^{-1} \le \pi^*$, and different
$\pi_0$ give different sequences.

## Depends on

- [Euler-equation economy with a zero lower bound on the policy rate](euler-equation-economy-with-a-zero-lower-bound-on-the-policy-rate.md)

## Proof depends on

None.

## Sources

- G. Ascari and S. Mavroeidis, "The unbearable lightness of equilibria in a low interest rate environment", *Journal of Monetary Economics* 127:1–17, 2022, <https://doi.org/10.1016/j.jmoneco.2022.01.003>, Section 2.1: the absorbing-state argument for the first support restriction of Proposition 1, with Figure 1 (printed p.4), and the absorbing-state condition $r^{-1} \le \pi^*$ in equation (4) (printed p.3).
