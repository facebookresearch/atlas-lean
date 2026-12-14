# Infinite-horizon optimality of the stabilizing Riccati feedback

Let $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{q \times n}$, $Q = C^\top C$, and $R \in \mathbb{R}^{m \times m}$ positive definite. Assume $(A, B)$ is stabilizable and $(C, A)$ is detectable. Let $P \succeq 0$ satisfy $P = \mathcal{R}(P)$, where $\mathcal{R}(M) = Q + A^\top M A - A^\top M B (R + B^\top M B)^{-1} B^\top M A$ is the [Riccati update](riccati-map.md), and let $K = (R + B^\top P B)^{-1} B^\top P A$. For an initial state $x_0$ and an input sequence $u = (u_k)_{k \ge 0}$, let $x_{k+1} = A x_k + B u_k$ and

$$J(x_0, u) = \sum_{k = 0}^{\infty} \big( x_k^\top Q x_k + u_k^\top R u_k \big) \in [0, \infty].$$

1. **Optimality on the finite-cost inputs.** For every input with $J(x_0, u) < \infty$,

    $$J(x_0, u) = x_0^\top P x_0 + \sum_{k = 0}^{\infty} (u_k + K x_k)^\top (R + B^\top P B)(u_k + K x_k),$$

    so $J(x_0, u) \ge x_0^\top P x_0$, with equality if and only if $u_k = -K x_k$ for every $k$.

2. **The feedback attains it.** The feedback input $u_k = -K x_k$ exists, has finite cost, and its cost equals $x_0^\top P x_0$.
3. **Bound by any stabilizing gain.** If $A - BL$ is convergent, the series $P_L = \sum_{k \ge 0} \big((A - BL)^\top\big)^k (Q + L^\top R L)(A - BL)^k$ converges and is the only solution of the Stein equation $P_L = (A - BL)^\top P_L (A - BL) + Q + L^\top R L$; the feedback $u_k = -L x_k$ has cost $x_0^\top P_L x_0$; the [Riccati iterates](riccati-cost-to-go.md) $M_N$ from zero satisfy $M_N \preceq P_L$ for every $N$; and $P \preceq P_L$.

## Remarks

Under these assumptions the fixed point $P$ is [the limit of the Riccati recursion from zero, the stabilizing solution](riccati-recursion-converges-to-the-stabilizing-solution.md), so $A - BK$ is convergent.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 8.4: the infinite-time problem, the bound $x^\top \Pi(\tau) x \le J_\infty(x, \omega)$ (8.56), the completion-of-squares argument for optimality and uniqueness (pp. 382–384), Theorem 41 (p. 384), and Lemma/Exercise 8.4.4, the discrete-time problem with the DARE under controllability (p. 385). These are stated for controllable systems, Theorem 41 in continuous time and Lemma/Exercise 8.4.4 as an exercise in discrete time; the discrete-time version above under stabilizability and detectability, and the bound by a stabilizing gain in part 3, are derived on the page.
