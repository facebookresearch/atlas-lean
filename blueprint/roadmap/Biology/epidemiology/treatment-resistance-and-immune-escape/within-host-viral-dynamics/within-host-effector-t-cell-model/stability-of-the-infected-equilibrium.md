# Stability of the infected equilibrium

This page asks how solutions of the within-host effector T-cell model behave near a steady state with a positive viral load. It uses the trace and determinant of the linearisation at that state.

**Model.** Viral load $V \ge 0$ and effector T cells $T > 0$ obey

$$\dot V = pV\Big(1 - \frac{V}{K}\Big) - c_T V T - cV, \qquad \dot T = s_T + r\,T\,G(V) - \delta_T T,$$

with replication rate $p$, carrying capacity $K$, non-immune clearance $c$, T-cell killing rate $c_T$, homeostatic supply $s_T$ and decay $\delta_T$, maximal activation rate $r$, and a bounded activation function with $G(0) = 0$ and $G'(V) > 0$ for $V > 0$ (for example the Hill function $G(V) = V^m/(V^m + k_T^m)$). All parameters are positive. Write $J(V, T)$ for the Jacobian matrix of the right-hand side,

$$J(V,T) = \begin{pmatrix} p\big(1 - \frac{V}{K}\big) - \frac{pV}{K} - c_T T - c & -c_T V \\ r\,T\,G'(V) & r\,G(V) - \delta_T \end{pmatrix}.$$

Let $E^\ast = (V^\ast, T^\ast)$ denote an equilibrium (a point where $\dot V = \dot T = 0$) with $V^\ast > 0$, and let the discriminant of $J(E^\ast)$ be the square of its trace minus four times its determinant.

**Theorem.** Whenever $E^\ast$ exists it is locally asymptotically stable: the trace of $J(E^\ast)$ is $-\big(pV^\ast/K + s_T/T^\ast\big) < 0$ and its determinant is $p s_T V^\ast/(K T^\ast) + c_T r V^\ast T^\ast G'(V^\ast) > 0$; it is a node or a spiral according to the sign of the discriminant.

## Depends on

- [Existence of a unique infected equilibrium](existence-of-a-unique-infected-equilibrium.md)

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Existence of a unique infected equilibrium](existence-of-a-unique-infected-equilibrium.md)

## Expansion

Using the equilibrium equations the Jacobian at $E^\ast$ simplifies to $\begin{pmatrix} -pV^\ast/K & -c_T V^\ast \\ r T^\ast G'(V^\ast) & -s_T/T^\ast \end{pmatrix}$, whose trace is negative and determinant positive.

## Sources

- A. E. S. Almocera, G. Quiroz and E. A. Hernandez-Vargas, "Stability analysis in COVID-19 within-host model with immune response", Communications in Nonlinear Science and Numerical Simulation 95 (2021), 105584, Theorem 3 (Section 2.2), <https://doi.org/10.1016/j.cnsns.2020.105584>, PMCID: PMC7606083.
