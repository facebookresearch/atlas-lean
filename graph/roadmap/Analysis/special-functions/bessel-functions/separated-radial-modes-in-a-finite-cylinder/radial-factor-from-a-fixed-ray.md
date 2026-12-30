# Recovering a continuous radial factor along one ray

Let $a,b>0$ and let $u$ be a real continuous function on the closed cylinder $x^2+y^2\le a^2$, $0\le z\le b$. Suppose $u$ is not identically zero and is $C^2$ in Cartesian coordinates in the interior, including the axis. Assume that for $0<r<a$, $0<z<b$ and $\theta\in\mathbb R$,

$$
u(r\cos\theta,r\sin\theta,z)=R(r)A(\theta,z)
$$

with real factors. No differential equation or regularity of the factors is assumed.

There exist $\theta_0\in\mathbb R$ and $z_0\in(0,b)$ with $A(\theta_0,z_0)\ne0$. For every such choice the function

$$
F(t)=\frac{u(t\cos\theta_0,t\sin\theta_0,z_0)}{A(\theta_0,z_0)},\qquad -a\le t\le a,
$$

is continuous on $[-a,a]$, is $C^2$ on $(-a,a)$, and agrees with $R$ on $(0,a)$. Thus $R$ is $C^2$ on $(0,a)$ and has a unique continuous extension to $[0,a]$. No agreement of different choices on the negative half of the diameter is required.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Expansion

Check the source for the regularity hypotheses on the Cartesian function. Separate the density argument giving a nonzero slice from the chain rule along its diameter.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021. The slice argument is in the contributing change.
