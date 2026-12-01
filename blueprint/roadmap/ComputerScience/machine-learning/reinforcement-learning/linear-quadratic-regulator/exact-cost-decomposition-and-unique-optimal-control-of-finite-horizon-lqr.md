# Exact cost decomposition for finite-horizon LQR

Let the states be indexed by a finite set $\sigma$ and the controls by a finite set $\iota$. Let $A \in \mathbb{R}^{\sigma \times \sigma}$, $B \in \mathbb{R}^{\sigma \times \iota}$, let $Q, Q_f \in \mathbb{R}^{\sigma \times \sigma}$ be symmetric positive semidefinite and $R \in \mathbb{R}^{\iota \times \iota}$ symmetric positive definite, and for an initial state $x_0 \in \mathbb{R}^\sigma$ and controls $u_0, u_1, \dots \in \mathbb{R}^\iota$ let $x_{t+1} = A x_t + B u_t$ and

$$J_T(x_0, u) = \sum_{t=0}^{T-1} \big(x_t^\top Q x_t + u_t^\top R u_t\big) + x_T^\top Q_f x_T .$$

Let $M_0 = Q_f$ and $M_{j+1} = \mathcal{R}(M_j)$ be the Riccati cost-to-go matrices, where $\mathcal{R}$ is the [Riccati update](riccati-map.md), $S_j = R + B^\top M_j B$ and $K_j = S_j^{-1} B^\top M_j A$. Then for every horizon $T$, initial state $x_0$ and control sequence $u$,

$$J_T(x_0, u) = x_0^\top M_T x_0 + \sum_{t=0}^{T-1} \big(u_t + K_{T-1-t} x_t\big)^\top S_{T-1-t} \big(u_t + K_{T-1-t} x_t\big).$$

**Proof.** Every $M_j$ is positive semidefinite and every $S_j$ positive definite, by induction from the positivity of the Riccati update. Write $V_j(x) = x^\top M_j x$. The completion of squares gives, for each $t$ with $j = T - 1 - t$,

$$x_t^\top Q x_t + u_t^\top R u_t + V_j(x_{t+1}) = V_{j+1}(x_t) + (u_t + K_j x_t)^\top S_j (u_t + K_j x_t).$$

Summing over $t < T$, each left-hand term $V_{T-1-t}(x_{t+1})$ with $t < T - 1$ cancels against the right-hand term $V_{T-(t+1)}(x_{t+1})$ of step $t + 1$, and $V_0(x_T) = x_T^\top Q_f x_T$, which gives the identity.

## Remarks

Each $S_j$ is positive definite, so $K_j$ is well defined: every $M_j$ is positive semidefinite, by induction from $M_0 = Q_f$, as the Riccati update preserves positive semidefiniteness ([The Riccati update preserves positive semidefiniteness](riccati-map-pos-semidef.md)), and $R$ is positive definite ([Positive definiteness of the LQR gain denominator](../../../../Analysis/control-theory/linear-quadratic-control/linear-quadratic-regulation/pos-def-r-add-transpose-mul-mul.md)).

The sum on the right is therefore nonnegative, and the minimum of $J_T(x_0, \cdot)$ is $x_0^\top M_T x_0$: no control sequence costs less ([Every control sequence costs at least the Riccati value](lqr-cost-ge.md)), and the feedback $u_t = -K_{T-1-t} x_t$ along its own trajectory attains it ([The linear feedback attains the Riccati value](lqr-cost-feedback.md)).

## Background

- [Every control sequence costs at least the Riccati value](lqr-cost-ge.md): the inequality $x_0^\top M_T x_0 \le J_T(x_0, u)$, which the decomposition refines to an identity

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 8.2: Theorem 37 and Lemma 8.2.1 (pp. 364–365), the continuous-time finite-horizon problem, where the Riccati feedback gives the unique optimal control and the value $x^\top P(t) x$, and Exercise 8.2.7 (p. 369), the discrete-time analogue with a Riccati difference equation, posed as an exercise. The discrete-time decomposition is proved on the page.
