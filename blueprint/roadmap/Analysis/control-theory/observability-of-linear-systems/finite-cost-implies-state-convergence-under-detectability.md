# Vanishing forcing of a stable system, and finite cost under detectability

Discrete time throughout.

1. **Stable system with vanishing forcing.** If $M \in \mathbb{C}^{n \times n}$ is convergent and $x(k+1) = M x(k) + v(k)$ with $v(k) \to 0$, then $x(k) \to 0$, for every initial state $x(0)$.
2. **Finite cost implies state convergence.** Let $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{q \times n}$, and let $R \in \mathbb{R}^{m \times m}$ be positive definite. Suppose $(C, A)$ is detectable: some $L$ makes $A + LC$ convergent. If $x(k+1) = A x(k) + B u(k)$ and

    $$\sum_{k \ge 0} \Big( \|C x(k)\|^2 + u(k)^\top R\, u(k) \Big) < \infty ,$$

    then $x(k) \to 0$.

## Background

- [Hautus test for stabilizability and detectability, discrete time](../pole-placement/hautus-test-for-stabilizability-and-detectability-discrete-time.md): a rank test for the detectability of $(C, A)$ used in part 2

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 7.3: Lemma 7.3.2 (a uniformly BIBO-stable behavior maps inputs tending to $0$ to outputs tending to $0$, p. 328), Proposition 7.3.3 (internal stability implies uniform BIBO stability, p. 328) and the observer argument for zero control in the proof of Lemma 7.3.4 (p. 329). These passages do not state the finite-cost implication for arbitrary controls.
