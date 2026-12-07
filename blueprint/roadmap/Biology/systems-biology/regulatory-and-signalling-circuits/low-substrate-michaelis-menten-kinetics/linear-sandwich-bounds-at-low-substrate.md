# Linear sandwich bounds at low substrate

This page compares the Michaelis–Menten reaction at low initial substrate with linear systems. It asks when the solution of the nonlinear system, and the solution of its linearization at the origin, can be bracketed component by component, for all times, by the explicit solutions of two linear comparison systems.

**Setting.** The irreversible mechanism $S + E \rightleftarrows C \to P + E$ with rate constants $k_1, k_{-1}, k_2$, total enzyme $e_0$ and initial data $(s, c)(0) = (s_0, 0)$ gives $\dot s = -k_1 e_0 s + (k_1 s + k_{-1}) c$, $\dot c = k_1 e_0 s - (k_1 s + k_{-1} + k_2) c$. Here $(s, c)$ denotes the solution of this system with initial value $(s_0, 0)$. Let $K_S = k_{-1}/k_1$, $K_M = (k_{-1}+k_2)/k_1$ and the Van Slyke–Cullen constant $K = k_2/k_1 = K_M - K_S$. Dropping the quadratic terms gives the linear system

$$\begin{pmatrix}\dot s\\ \dot c\end{pmatrix} = \begin{pmatrix} -k_1 e_0 & k_{-1}\\ k_1 e_0 & -(k_{-1} + k_2)\end{pmatrix}\begin{pmatrix} s\\ c\end{pmatrix},$$

whose solution $(s^*, c^*)$ with initial value $(s_0, 0)$ is an explicit sum of two exponentials with rates $\frac{k_1}{2}\bigl((K_M + e_0) \mp \sqrt{(K_M - e_0)^2 + 4K_S e_0}\bigr)$, namely, with $\Delta = (K_M - e_0)^2 + 4K_S e_0$,

$$\begin{pmatrix} s^*\\ c^*\end{pmatrix} = \frac{s_0}{2\sqrt{\Delta}}\left[\begin{pmatrix}(K_M - e_0) + \sqrt{\Delta}\\ 2e_0\end{pmatrix} e^{-\frac{k_1}{2}\left((K_M + e_0) - \sqrt{\Delta}\right)t} + \begin{pmatrix}-(K_M - e_0) + \sqrt{\Delta}\\ -2e_0\end{pmatrix} e^{-\frac{k_1}{2}\left((K_M + e_0) + \sqrt{\Delta}\right)t}\right].$$

Let $(s_{\mathrm{low}}, c_{\mathrm{low}})$ be the explicit solution with $K_M$ replaced by $K_M + s_0$, and $(s_{\mathrm{up}}, c_{\mathrm{up}})$ the one with $K_S$ replaced by $K_S + s_0$. These are the solutions with initial value $(s_0, 0)$ of the linear systems whose matrix has the entry $-(k_{-1} + k_2)$ replaced by $-(k_1 s_0 + k_{-1} + k_2)$, respectively the entry $k_{-1}$ replaced by $k_1 s_0 + k_{-1}$.

**Theorem.** If $s_0 < K$, then for all $t \ge 0$
$$s_{\mathrm{low}} \le s, s^* \le s_{\mathrm{up}}, \qquad c_{\mathrm{low}} \le c, c^* \le c_{\mathrm{up}} .$$

## Depends on

- [Rigorous QSSA](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)

## Proof depends on

None.

## Expansion

On a convex positively invariant region with $0 \le s \le s_0$ and $c < e_0$ the Michaelis–Menten vector field is cooperative (nonnegative off-diagonal Jacobian entries), and it lies between the two linear fields obtained by bounding the quadratic terms using $0 \le s \le s_0$. Kamke's comparison theorem for cooperative systems then traps the true solution between the two explicit linear solutions.

## Sources

- J. Eilertsen, S. Schnell, S. Walcher, "The Michaelis–Menten reaction at low substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation", *Bulletin of Mathematical Biology* 86(6) (2024), 68, Proposition 2(d), <https://doi.org/10.1007/s11538-024-01295-z> (preprint arXiv:2403.05507).
