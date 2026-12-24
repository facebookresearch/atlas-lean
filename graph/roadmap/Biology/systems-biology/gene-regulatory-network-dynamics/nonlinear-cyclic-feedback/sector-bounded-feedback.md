# A linear block with sector-bounded feedback

In Arcak and Sontag's Corollary 2, the cycle has $n\ge 3$ blocks with real inputs $u_i$ and outputs $y_i$. For $1\le i<n$, the block $H_i$ has a $C^1$ storage function $V_i$ and a gain $\gamma_i>0$ with

$$
\dot V_i\le -y_i^2+\gamma_i u_i y_i.
$$

The last block $H_n$ is linear with transfer function $\gamma_n a_n/(s+a_n)$ in the Laplace variable $s$, where $a_n,\gamma_n>0$. The inputs are $u_i=y_{i-1}$ for $2\le i\le n$ and $u_1=-\psi(y_n)$. The time-invariant nonlinearity $\psi$ vanishes only at zero and has sector bound $\kappa$ as in (22): $0\le y\psi(y)\le\kappa y^2$ for real $y$.

Corollary 2 extends the relaxed condition of Tyson and Othmer. Its secant condition (27) is

$$
\kappa\prod_{i=1}^n\gamma_i < \sec(\pi/n)^n.
$$

For the feedback laws of Corollary 2 satisfying (27), there are positive weights $d_i$ and a constant $\varepsilon>0$ such that the Lyapunov function and its derivative along the cycle satisfy

$$
V=\sum_{i=1}^{n-1}d_i V_i+d_n\int_0^{y_n}\psi(\tau)\,d\tau,
\qquad
\dot V\le -\varepsilon\left(\sum_{i=1}^{n-1} y_i^2+\psi(y_n)^2\right).
$$

## Depends on

- [Secant condition for a cyclic matrix](../is-diagonally-stable-cyclic-matrix-iff.md)

## Proof depends on

- [Weighted storage for a negative-feedback cycle](weighted-storage.md)

## Expansion

1. The class of feedback laws $\psi$ in Corollary 2, including the regularity needed for the integral storage and its time derivative.
2. Output strict passivity of the linear block with output $\psi(y_n)$ and gain $\gamma_n\kappa$.

## Sources

- M. Arcak and E. D. Sontag, Diagonal stability of a class of cyclic systems and its connection with the secant criterion, Automatica 42 (2006), 1531–1537, Corollary 2, conditions (22) and (27). <https://doi.org/10.1016/j.automatica.2006.04.009>
