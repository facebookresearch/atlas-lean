# Canic-Kim analysis of the quasilinear 1D arterial flow system

The one-dimensional model of blood flow in a compliant artery is strictly hyperbolic and genuinely nonlinear; classical solutions exist until an explicit breakdown time, compressive pulses form shocks, and for physiological data this time exceeds a cardiac cycle.

Let flow in an axisymmetric compliant vessel be described for $x\in\mathbb{R}$, $t\ge0$ by $A_t+(Au)_x=0$ and $u_t+uu_x+p(A)_x/\rho=0$, with blood density $\rho>0$ and tube law $p(A)=\frac{\beta}{A_0}(\sqrt A-\sqrt{A_0})$ for constants $\beta,A_0>0$, so that $c(A)=\sqrt{A\,p'(A)/\rho}>0$ for $A>0$. Let the initial data be $C^1$ with bounded derivatives, $A(\cdot,0)\ge A_{\min}>0$ and $|u(\cdot,0)|<c(A(\cdot,0))$.

**Theorem (Canic and Kim, 2003).** Under the hypotheses above the system is strictly hyperbolic with eigenvalues $\lambda_\pm=u\pm c(A)$ and genuinely nonlinear on $\{A>0\}$. Its Riemann invariants $w_\pm=u\pm\int_{A_0}^{A}c(s)/s\,ds$ are transported along the characteristics, and a classical solution exists on $[0,T^*)$ with

$$
T^*\ge\frac{C}{\sup_x\max\bigl(\partial_xw_+(x,0)^-,\ \partial_xw_-(x,0)^-\bigr)}
$$

for a constant $C>0$ depending on bounds of the data, where $s^-=\max(-s,0)$ (the bound is infinite if neither invariant is initially decreasing). If an initial Riemann invariant is strictly decreasing somewhere, its gradient blows up in finite time, forming a shock.

## Depends on

- [One-dimensional blood-flow model with viscous damping and a power-law tube law](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md)

## Proof depends on

- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/hyperbolic-pde-boundary-stabilization/riemann-invariants-and-characteristic-coordinates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The one-dimensional area-velocity system for flow in a compliant axisymmetric vessel and its characteristic speeds
2. Riemann invariants, strict hyperbolicity and genuine nonlinearity on the physiological state space
3. Lower bound on the breakdown time of classical solutions and the criterion for shock formation

## Sources

- [S. Canic and E. H. Kim, *Mathematical analysis of the quasilinear effects in a hyperbolic model blood flow through compliant axi-symmetric vessels*, Math. Methods Appl. Sci. 26 (2003), 1161-1186](https://doi.org/10.1002/mma.407)
