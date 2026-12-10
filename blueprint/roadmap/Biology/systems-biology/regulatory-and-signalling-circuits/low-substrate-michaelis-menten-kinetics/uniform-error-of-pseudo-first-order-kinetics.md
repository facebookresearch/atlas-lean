# Uniform error of pseudo-first-order kinetics

This page measures how well the linear system obtained by dropping the quadratic terms approximates the Michaelis–Menten reaction at low initial substrate. It asks how the approximation error behaves as the initial substrate $s_0$ shrinks, uniformly over all times and over a compact range of parameters.

**Setting.** The irreversible mechanism $S + E \rightleftarrows C \to P + E$ with rate constants $k_1, k_{-1}, k_2$, total enzyme $e_0$ and initial data $(s, c)(0) = (s_0, 0)$ gives $\dot s = -k_1 e_0 s + (k_1 s + k_{-1}) c$, $\dot c = k_1 e_0 s - (k_1 s + k_{-1} + k_2) c$. Here $(s, c)$ denotes the solution of this system with initial value $(s_0, 0)$. Let $K_S = k_{-1}/k_1$, $K_M = (k_{-1}+k_2)/k_1$ and the Van Slyke–Cullen constant $K = k_2/k_1 = K_M - K_S$. Dropping the quadratic terms gives the linear system

$$\begin{pmatrix}\dot s\\ \dot c\end{pmatrix} = \begin{pmatrix} -k_1 e_0 & k_{-1}\\ k_1 e_0 & -(k_{-1} + k_2)\end{pmatrix}\begin{pmatrix} s\\ c\end{pmatrix},$$

whose solution $(s^*, c^*)$ with initial value $(s_0, 0)$ is an explicit sum of two exponentials with rates $\frac{k_1}{2}\bigl((K_M + e_0) \mp \sqrt{(K_M - e_0)^2 + 4K_S e_0}\bigr)$, namely, with $\Delta = (K_M - e_0)^2 + 4K_S e_0$,

$$\begin{pmatrix} s^*\\ c^*\end{pmatrix} = \frac{s_0}{2\sqrt{\Delta}}\left[\begin{pmatrix}(K_M - e_0) + \sqrt{\Delta}\\ 2e_0\end{pmatrix} e^{-\frac{k_1}{2}\left((K_M + e_0) - \sqrt{\Delta}\right)t} + \begin{pmatrix}-(K_M - e_0) + \sqrt{\Delta}\\ -2e_0\end{pmatrix} e^{-\frac{k_1}{2}\left((K_M + e_0) + \sqrt{\Delta}\right)t}\right].$$

The positive orthant is the set of parameter vectors $(e_0, k_1, k_{-1}, k_2)$ whose four entries are all positive.

**Theorem.** For parameters $(e_0, k_1, k_{-1}, k_2)$ in a compact subset of the positive orthant, with $K^* = \min k_2/k_1$ over it, there is a constant $C$ such that for $0 < s_0 \le K^*/2$ and all $t \ge 0$
$$\Bigl|\frac{s - s^*}{s_0}\Bigr| \le C s_0, \qquad \Bigl|\frac{c - c^*}{s_0}\Bigr| \le C s_0 .$$
Thus $s_0 \ll K$ suffices for pseudo-first-order kinetics, independently of $e_0$.

## Depends on

- [Rigorous QSSA](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)

## Proof depends on

- [Linear sandwich bounds at low substrate](linear-sandwich-bounds-at-low-substrate.md)

## Expansion

Kamke's comparison theorem for cooperative systems traps the true solution between the two explicit linear solutions, and their difference is $O(s_0^2)$ uniformly in time. Unlike the standard quasi-steady-state reduction, the linear approximation is valid with or without fast–slow separation.

## Sources

- J. Eilertsen, S. Schnell, S. Walcher, "The Michaelis–Menten reaction at low substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation", *Bulletin of Mathematical Biology* 86(6) (2024), 68, Proposition 2(e), <https://doi.org/10.1007/s11538-024-01295-z> (preprint arXiv:2403.05507).
