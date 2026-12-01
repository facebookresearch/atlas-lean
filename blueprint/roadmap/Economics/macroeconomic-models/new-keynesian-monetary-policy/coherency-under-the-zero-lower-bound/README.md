# Coherency under the zero lower bound

A model is coherent when it has a bounded solution and complete when that bounded solution is unique. In the simplest
Euler-equation economy with an active Taylor rule cut off at a zero lower bound, and with the discount factor constant at
$r^{-1}$, a bounded deterministic (fundamental) inflation path exists if and only if $r^{-1} \le \pi^*$; when it exists, the
bounded ones are exactly the paths starting at or below the target, so there are infinitely many.

## Idea

In logs, $\hat\pi_t = \log(\pi_t/\pi^*)$, the equilibrium condition becomes $\hat\pi_{t+1} = \max\{-\log(r\pi^*), \psi\hat\pi_t\}$.
With $\psi > 1$ the unconstrained branch pushes any positive $\hat\pi$ off to infinity, while the floor $-\log(r\pi^*)$ is
positive exactly when $r\pi^* < 1$. So either the floor forces every path above zero and then to infinity, or every path
starting at or below zero stays there, and from the next period on also stays at or above the floor.

## Statements

- [Bounded inflation paths under a constant discount factor](bounded-inflation-paths-under-a-constant-discount-factor.md)
- [Euler-equation economy with a zero lower bound on the policy rate](euler-equation-economy-with-a-zero-lower-bound-on-the-policy-rate.md)

## Sources

- G. Ascari and S. Mavroeidis, "The unbearable lightness of equilibria in a low interest rate environment", *Journal of Monetary Economics* 127:1–17, 2022, <https://doi.org/10.1016/j.jmoneco.2022.01.003>, Section 2.1.
