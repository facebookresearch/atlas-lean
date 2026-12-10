# Slow mode of the linear Michaelis–Menten system

This page studies the linear system obtained from the Michaelis–Menten reaction at low substrate by dropping the quadratic terms. It asks what the slow eigenvalue, the reduced one-dimensional equation and the slow eigenspace of this linear system look like when its two timescales are well separated.

**Setting.** The irreversible mechanism $S + E \rightleftarrows C \to P + E$ with rate constants $k_1, k_{-1}, k_2$ and total enzyme $e_0$ gives $\dot s = -k_1 e_0 s + (k_1 s + k_{-1}) c$, $\dot c = k_1 e_0 s - (k_1 s + k_{-1} + k_2) c$. Let $K_S = k_{-1}/k_1$, $K_M = (k_{-1}+k_2)/k_1$ and the Van Slyke–Cullen constant $K = k_2/k_1 = K_M - K_S$. Dropping the quadratic terms gives the linear system

$$\begin{pmatrix}\dot s\\ \dot c\end{pmatrix} = \begin{pmatrix} -k_1 e_0 & k_{-1}\\ k_1 e_0 & -(k_{-1} + k_2)\end{pmatrix}\begin{pmatrix} s\\ c\end{pmatrix},$$

in the variables $(s, c)$. The eigenvalues of its matrix are $\lambda_{1,2} = -\frac{k_1}{2}\bigl((K_M + e_0) \mp \sqrt{(K_M - e_0)^2 + 4K_S e_0}\bigr)$, both real and negative. The slow eigenvalue is $\lambda_1$, the one of smaller absolute value, and the slow eigenspace is its eigenspace. The two eigenvalues are well separated when $\frac{4Ke_0}{(K_M + e_0)^2} \ll 1$.

**Theorem.** When the two eigenvalues are well separated, the slow eigenvalue is approximately $-k_2 e_0/(K_M + e_0)$, the reduced equation is $\frac{d}{dt}(s, c) = -\frac{k_2 e_0}{K_M + e_0}(s, c)$, and the slow eigenspace is asymptotic to the span of $\bigl(K_M - \frac{K e_0}{K_M + e_0},\ e_0\bigr)$.

## Depends on

- [Rigorous QSSA](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)

## Proof depends on

None.

## Expansion

Unlike the standard quasi-steady-state reduction, the linear approximation is valid with or without fast–slow separation; when separation is present it reduces further to a single exponential decay at the familiar rate $k_2 e_0/(K_M + e_0)$.

## Sources

- J. Eilertsen, S. Schnell, S. Walcher, "The Michaelis–Menten reaction at low substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation", *Bulletin of Mathematical Biology* 86(6) (2024), 68, Proposition 3(a) and (b), <https://doi.org/10.1007/s11538-024-01295-z> (preprint arXiv:2403.05507).
