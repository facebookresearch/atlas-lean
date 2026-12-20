# Pointwise and dynamic discrete-time integral quadratic constraints

A discrete-time Integral Quadratic Constraint (IQC) characterizes an uncertain operator $\Delta$ by filtering its input-output pair $(y, u)$ through a stable linear dynamical system $\Psi$ and requiring the filtered output $z = \Psi(y, u)$ to satisfy a weighted quadratic inequality with symmetric multiplier $M$.

Let $\Delta \colon \mathbb{R}^d \to \mathbb{R}^d$ be an operator with equilibrium $(y_\star, u_\star = \Delta(y_\star))$, let $\Psi = (A_\Psi, B_{\Psi}^y, B_{\Psi}^u, C_\Psi, D_{\Psi}^y, D_{\Psi}^u)$ be a causal discrete-time LTI filter with state $\zeta_k$ initialized at $\zeta_0 = 0$ and output

$$
\zeta_{k+1} = (A_\Psi \otimes I_d)\,\zeta_k + (B_\Psi^y \otimes I_d)(y_k - y_\star) + (B_\Psi^u \otimes I_d)(u_k - u_\star),
$$

$$
z_k = (C_\Psi \otimes I_d)\,\zeta_k + (D_\Psi^y \otimes I_d)(y_k - y_\star) + (D_\Psi^u \otimes I_d)(u_k - u_\star),
$$

and let $M \in \mathbb{S}^{n_z}$ be a symmetric matrix. Let $\rho \in (0, 1]$.

- **Pointwise quadratic constraint:** $\Psi$ is memoryless ($n_\Psi = 0$, $z_k = (y_k - y_\star, u_k - u_\star)$) and $z_k^\top (M \otimes I_d) z_k \ge 0$ holds for every $k \ge 0$.
- **$\rho$-hard IQC:** For every finite horizon $N \ge 0$ and every input sequence $(y_k)_{k=0}^{N}$ with $u_k = \Delta(y_k)$, $\sum_{k=0}^{N} \rho^{-2k} z_k^\top (M \otimes I_d) z_k \ge 0$.
- **Soft IQC:** The unweighted ($N \to \infty$, $\rho = 1$) inequality $\sum_{k=0}^{\infty} z_k^\top (M \otimes I_d) z_k \ge 0$ holds for all square-summable input sequences $y - y_\star \in \ell_2^d$.

Every pointwise quadratic constraint is automatically a $\rho$-hard IQC for every $\rho \in (0, 1]$. Dynamic $\rho$-hard IQCs capture memory across iterations (such as cyclic monotonicity of $\nabla f$) and can yield sharper convergence rates than pointwise constraints alone.

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Proof depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)

## Sources

- A. Megretski and A. Rantzer, "System analysis via integral quadratic constraints," *IEEE Transactions on Automatic Control* 42(6):819–830, 1997, Section II, [doi:10.1109/9.587335](https://doi.org/10.1109/9.587335).
- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Definition 3 and Section 3, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
