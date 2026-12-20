# Lur'e feedback formulation of iterative optimization algorithms

The Lessard–Recht–Packard framework models a stationary first-order optimization algorithm as a discrete-time Lur'e feedback interconnection between a known linear time-invariant (LTI) dynamical system $G = (A, B, C, D)$ and a static nonlinear uncertainty block $\Delta = \nabla f$.

Let $d \ge 1$ be the decision dimension and let $n \ge 1$ be the number of scalar algorithm state variables. Given matrices $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times 1}$, $C \in \mathbb{R}^{1 \times n}$, and $D \in \mathbb{R}$ (more generally $B \in \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times m}$ for $m$-oracle methods), the **Lur'e feedback interconnection** of the lifted LTI system $(A \otimes I_d,\, B \otimes I_d,\, C \otimes I_d,\, D \otimes I_d)$ with $\Delta \colon \mathbb{R}^d \to \mathbb{R}^d$ ($\Delta = \nabla f$) evolves according to

$$
\xi_{k+1} = (A \otimes I_d)\,\xi_k + (B \otimes I_d)\,u_k, \qquad y_k = (C \otimes I_d)\,\xi_k + (D \otimes I_d)\,u_k, \qquad u_k = \Delta(y_k) \qquad (k \ge 0).
$$

For an unconstrained convex objective $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with minimizer $y_\star$ satisfying $u_\star := \nabla f(y_\star) = 0$, a fixed point $\xi_\star \in \mathbb{R}^{nd}$ satisfies $\xi_\star = (A \otimes I_d)\xi_\star$ and $y_\star = (C \otimes I_d)\xi_\star$. Shifting to error coordinates $\tilde{\xi}_k := \xi_k - \xi_\star$, $\tilde{y}_k := y_k - y_\star$, and $\tilde{u}_k := u_k - u_\star$ preserves the exact same matrices $(A, B, C, D)$ while placing the equilibrium at the origin. Because the matrices act Kronecker-productwise via $\otimes I_d$, stability and rate LMIs have size independent of the problem dimension $d$.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Proof depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 2 and Section 4.1, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
