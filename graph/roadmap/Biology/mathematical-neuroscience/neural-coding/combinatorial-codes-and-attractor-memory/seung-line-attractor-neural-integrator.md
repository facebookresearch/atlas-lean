# Seung line-attractor theory of the neural integrator

A linear recurrent network integrates its input and holds persistent activity only if its weight matrix has an eigenvalue exactly one on the input mode; a mistuned eigenvalue $\lambda$ gives a persistence time $\tau/|1 - \lambda|$.

Let $\tau \dot x = -x + W x + b\, u(t)$ with $x \in \mathbb{R}^n$, $\tau > 0$, $W$ diagonalizable with real eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ and eigenvectors $e_k$ with dual basis $e_k^\ast$, input direction $b$ with $\langle e_1^\ast, b \rangle \ne 0$, and $\lambda_k < 1$ for $k \ge 2$.

**Theorem (Seung, 1996).** Under the hypotheses above, the mode amplitude $a_1 = \langle e_1^\ast, x \rangle$ obeys $\tau \dot a_1 = -(1 - \lambda_1) a_1 + \langle e_1^\ast, b \rangle u(t)$, so the network integrates its input along $e_1$ exactly if and only if $\lambda_1 = 1$; for $\lambda_1 < 1$ the persistent activity decays with time constant $\tau/(1 - \lambda_1)$, and for $\lambda_1 > 1$ it grows with time constant $\tau/(\lambda_1 - 1)$, that is

$$
\tau_{\mathrm{eff}} = \frac{\tau}{|1 - \lambda_1|} ,
$$

decay for $\lambda_1 < 1$ and growth for $\lambda_1 > 1$. For nonlinear networks the analogous integrator is a curve of equilibria that attracts nearby states in its normal directions (a line attractor); Seung's oculomotor model is built on such a curve.

## Depends on

None.

## Proof depends on

- [Asymptotic stability implies Lyapunov stability](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-on-2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Eigenmode decomposition of a linear recurrent network.
2. Integration and the tau/|1 - lambda| time constant of a mistuned mode.
3. Line attractors in nonlinear networks via Lyapunov functions.

## Sources

- [H. S. Seung, *How the brain keeps the eyes still*, Proc. Natl. Acad. Sci. USA 93 (1996), 13339-13344](https://doi.org/10.1073/pnas.93.23.13339)
