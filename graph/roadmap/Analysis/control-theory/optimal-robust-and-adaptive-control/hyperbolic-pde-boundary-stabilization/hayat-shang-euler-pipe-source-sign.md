# The Hayat–Shang source condition for positive isentropic Euler pipe flow

Let $L>0$ and consider isentropic Euler flow on $[0,L]$ at times $t\ge0$, with gas density $\rho>0$ and velocity $V>0$. Let the pressure law $\Pi:(0,\infty)\to\mathbb R$ be $C^2$ with $\Pi'>0$. Let $\theta=\lambda/D$, where $\lambda>0$ is the friction coefficient and $D>0$ is the pipe diameter. Let $g>0$ be the gravitational acceleration and $\alpha\in C^2([0,L];\mathbb R)$ the pipe inclination angle. The equations are

$$
\begin{aligned}
\partial_t\rho+\partial_x(\rho V)&=0,\\
\partial_t V+V\partial_x V+\frac{\partial_x[\Pi(\rho(t,x))]}{\rho}+\frac{\theta}{2}V|V|+g\sin\alpha(x)&=0.
\end{aligned}
$$

In the density–velocity formulation, take the potential $P$ with $\partial_\rho P(\rho)=\Pi'(\rho)/\rho$ and no explicit dependence on $x$; its additive constant is immaterial. The source is $S(\rho,V,x)=\theta V|V|/2+g\sin\alpha(x)$. At every $C^2$ steady profile with $\rho_*>0$ and $0<V_*<\sqrt{\Pi'(\rho_*)}$ throughout the interval, the Hayat–Shang source expression is $\theta V_*$ and is strictly positive.

## Depends on

- [Subcritical density–velocity balance laws and the Hayat–Shang source condition](hayat-shang-subcritical-source-condition.md)

## Proof depends on

None.

## Sources

- A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, J. Math. Pures Appl. 153 (2021), 187–212, doi:10.1016/j.matpur.2021.07.001, HAL hal-02190778v2, Section 2.3, equation (2.35) and the source-derivative computation immediately following it.
