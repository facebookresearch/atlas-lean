# The state-transition matrix of a time-varying system is not the exponential of the integral

Let $n \in \mathbb{N}$, write $I$ for the identity matrix and $\exp$ for the matrix exponential, and integrate matrices entrywise. For a continuous $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ let $\Phi(t, \sigma)$ be the state-transition matrix, the solution of $\partial_t \Phi(t, \sigma) = A(t)\Phi(t, \sigma)$ with $\Phi(\sigma, \sigma) = I$, so that $x(t) = \Phi(t, \sigma)x(\sigma)$ for solutions of $\dot x = A(t)x$.

1. **Commuting case.** Let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous, let $\sigma \le t$, and let $\Phi : \mathbb{R} \to \mathbb{R}^{n \times n}$ satisfy $\Phi(\sigma) = I$ and $\Phi'(u) = A(u)\Phi(u)$ for every $u \in \mathbb{R}$, so that $\Phi(u) = \Phi(u, \sigma)$. If $A(u)A(v) = A(v)A(u)$ for all $u, v \in [\sigma, t]$, then $\Phi(t) = \exp\big(\int_\sigma^t A(u)\, du\big)$.
2. **Noncommuting witness.** Let $A(u) = \begin{bmatrix} 0 & u \\ 0 & 1 \end{bmatrix}$ for $u \in \mathbb{R}$. Then $A(u)$ and $A(v)$ do not commute whenever $u \ne v$, and every $\Phi : \mathbb{R} \to \mathbb{R}^{2 \times 2}$ with $\Phi(0) = I$ and $\Phi'(u) = A(u)\Phi(u)$ for every $u \in \mathbb{R}$ satisfies

    $$\Phi(1) = \begin{bmatrix} 1 & 1 \\ 0 & e \end{bmatrix} \ne \begin{bmatrix} 1 & \tfrac{e - 1}{2} \\ 0 & e \end{bmatrix} = \exp\Big(\int_0^1 A(s)\, ds\Big).$$

3. **Order of an ordered product.** Let $A_1, A_2 \in \mathbb{R}^{n \times n}$, and let $\Phi : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous on $[0, 2]$ with $\Phi(0) = I$, with right derivative $A_1\Phi(u)$ at every $u \in [0, 1)$ and right derivative $A_2\Phi(u)$ at every $u \in [1, 2)$: the transition matrix from $0$ of the piecewise-constant system equal to $A_1$ on $[0, 1)$ and to $A_2$ on $[1, 2)$. Only right derivatives are required, so the coefficient and the derivative may jump at $1$. Then $\Phi(2)$ is the ordered product $e^{A_2}e^{A_1}$, with the later factor on the left. For $A_1 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and $A_2 = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$, $e^{A_2}e^{A_1} = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$ differs from the reversed product $e^{A_1}e^{A_2} = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$.

## Background

- [Fundamental matrix of a linear system](fundamental-matrix-linear-system.md): the fundamental matrix of a time-varying linear system

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, <https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Appendix C.4, pp. 487–488: (C.24) defines the fundamental solution. The composition law, inverse law and exponential formula for a constant matrix are posed as an exercise in C.4.1(b),(c),(e). The commuting criterion and both examples are the page’s deductions, not statements credited to the exercise.
