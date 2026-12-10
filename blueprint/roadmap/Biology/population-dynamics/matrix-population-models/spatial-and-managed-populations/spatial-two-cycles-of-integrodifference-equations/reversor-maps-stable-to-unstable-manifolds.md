# Reversor maps stable to unstable manifolds

This page concerns time-reversible vector fields with a linear reversor, and asks how the reversor acts on an equilibrium and on its stable and unstable manifolds.

**Setting.** Let $\dot x=f(x)$ be a vector field on $\mathbb{R}^n$ with flow $\varphi$. An *involution* is a map $R$ with $R=R^{-1}$. The vector field is *time-reversible* with *reversor* $R$ if $R$ is an involution and, whenever $x(t)$ is a solution, $y(t)=R(x(-t))$ is also a solution of $\dot y=f(y)$; for a linear $R$ this reads $Rf(x)=-f(Rx)$. An equilibrium is a point $\tilde x$ with $f(\tilde x)=0$. Its stable and unstable manifolds are

$$W^s(\tilde x)=\{x_0:\lim_{t\to+\infty}\varphi(t,x_0)=\tilde x\},\qquad W^u(\tilde x)=\{x_0:\lim_{t\to-\infty}\varphi(t,x_0)=\tilde x\},$$

and for a set $W$, $RW=\{Rx:x\in W\}$.

**Theorem.** If $\dot x=f(x)$ is time-reversible with linear reversor $R$ ($Rf(x)=-f(Rx)$) and $\tilde x$ is an equilibrium, then $R\tilde x$ is an equilibrium and $W^u(R\tilde x)=R\,W^s(\tilde x)$.

**Remark.** The first-order system of [Spatial 2-cycles as heteroclinic orbits](spatial-2-cycles-as-heteroclinic-orbits.md) is time-reversible with the linear reversor $R(x_1,x_2,x_3,x_4)=(x_3,-x_4,x_1,-x_2)$, and $R\tilde x^{(+)}=\tilde x^{(-)}$ for its equilibria $\tilde x^{(-)}=(n_-,0,n_+,0)$ and $\tilde x^{(+)}=(n_+,0,n_-,0)$. Applied to this reversible system, the theorem halves the connecting-orbit problem: it suffices to find an orbit from $W^u(\tilde x^{(-)})$ to the fixed set $\{x:Rx=x\}$ of the reversor.

## Sources

- K. Church, K. Constantineau, J.-P. Lessard, "Spatially inhomogeneous two-cycles in an integrodifference equation", *SIAM Journal on Applied Dynamical Systems* 25(4) (2026), 2686–2736, Theorem 2.5 (Section 2.2), <https://doi.org/10.1137/25m1814347> (preprint arXiv:2510.21134).
