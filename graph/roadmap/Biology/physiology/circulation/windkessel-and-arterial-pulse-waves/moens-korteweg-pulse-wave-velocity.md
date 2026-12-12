# Moens–Korteweg pulse-wave velocity

Linearizing the inviscid one-dimensional compliant-artery balance laws about a resting uniform cross-section yields the one-dimensional wave equation with Bramwell–Hill speed, reducing for a thin-walled elastic tube to the Moens–Korteweg pulse-wave velocity.

**Theorem.** Consider the inviscid, flat-profile ($\mu = 0$, $\alpha = 1$) balance laws of the [one-dimensional blood-flow model](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md) with a general $C^1$ strictly increasing pressure–area tube law $p(A)$ satisfying $p'(A_0) > 0$ at reference cross-sectional area $A_0 > 0$ and fluid density $\rho > 0$:

$$A_t + Q_x = 0, \qquad Q_t + \Bigl(\frac{Q^2}{A}\Bigr)_x + \frac{A}{\rho}\,p(A)_x = 0.$$

**1. (Linearized wave equation and Bramwell–Hill speed.)** Writing $A = A_0 + a$ and $Q = q$ and dropping quadratic terms in $(a, q)$ yields the first-order hyperbolic system $a_t + q_x = 0$, $q_t + c_0^2 a_x = 0$ (hence $a_{tt} = c_0^2 a_{xx}$ and $q_{tt} = c_0^2 q_{xx}$ for $C^2$ solutions) with characteristic pulse-wave velocity

$$c_0 = \sqrt{\frac{A_0}{\rho}\,p'(A_0)} = \sqrt{\frac{A_0}{\rho\,C_A}},$$

where $C_A = (p'(A_0))^{-1} > 0$ is the cross-sectional area compliance.

**2. (Moens–Korteweg formula.)** For a thin-walled linear-elastic cylindrical artery of equilibrium radius $r_0 > 0$ ($A_0 = \pi r_0^2$), wall thickness $h > 0$, and circumferential Young's modulus $E > 0$ obeying Laplace's hoop-tension relation $p(r) - p_0 = \frac{E h}{r_0^2}(r - r_0)$ near $r_0$, differentiating with respect to $A = \pi r^2$ at $r = r_0$ gives $p'(A_0) = \frac{E h}{2 \pi r_0^3}$, hence

$$c_0 = \sqrt{\frac{E h}{2 \rho r_0}}.$$

**Proof sketch.** Linearizing $Q^2/A$ around $(A_0, 0)$ gives zero at first order and linearizing $(A/\rho) p'(A) A_x$ gives $(A_0 p'(A_0)/\rho) a_x = c_0^2 a_x$. Cross-differentiating $a_t + q_x = 0$ and $q_t + c_0^2 a_x = 0$ yields $a_{tt} = c_0^2 a_{xx}$. For the thin-walled tube law, $dA/dr = 2\pi r$, so $p'(A_0) = (dp/dr)|_{r_0} / (2\pi r_0) = E h / (2\pi r_0^3)$, and substituting $A_0 = \pi r_0^2$ into $\sqrt{A_0 p'(A_0)/\rho}$ gives $\sqrt{E h / (2\rho r_0)}$.

## Depends on

- [One-dimensional blood-flow model with viscous damping and a power-law tube law](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md)

## Proof depends on

- [One-dimensional blood-flow model with viscous damping and a power-law tube law](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md)

## Sources

- A. Quarteroni and L. Formaggia, "Mathematical modelling and numerical simulation of the cardiovascular system", in *Handbook of Numerical Analysis*, Vol. XII, Elsevier (2004), Section 4 (linearized 1D arterial wave speed and Moens–Korteweg formula), <https://doi.org/10.1016/S1570-8659(03)12001-7>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 11 (arterial pulse wave propagation and Moens–Korteweg velocity), <https://doi.org/10.1007/978-0-387-79388-7>.
