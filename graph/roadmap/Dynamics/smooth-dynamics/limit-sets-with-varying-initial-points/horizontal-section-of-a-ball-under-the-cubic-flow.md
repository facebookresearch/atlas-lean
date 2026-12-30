# Horizontal section of a ball under the cubic flow

Let $\Phi$ be the forward flow of $\dot x=x(1-x^2)$, $\dot y=-y$ on the Euclidean plane. For $r>0$, $t\ge0$ write $A_t=\Phi(t,B_r(0))$ for the image of the open ball centered at zero and put

$$
R_t=\frac{r}{\sqrt{r^2+(1-r^2)e^{-2t}}}.
$$

Then

$$
(-R_t,R_t)\times\{0\}\subseteq A_t\subseteq
(-R_t,R_t)\times(-re^{-t},re^{-t}).
$$

In particular the horizontal projection and the section at height zero give the same open interval. For every $|u|<1$ the point

$$
\left(\frac{u e^{-t}}{\sqrt{1-u^2+u^2 e^{-2t}}},0\right)
$$

maps to $(u,0)$ at time $t$ and lies in $B_r(0)$ for all sufficiently large $t$. Both $R_t\to1$ and $re^{-t}\to0$ as $t\to+\infty$.

## Depends on

- [Decoupled cubic flow in the plane](decoupled-cubic-flow-in-the-plane.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Forward uniqueness](../stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md)
- [Scalar exponential solution](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)
- The intermediate value theorem and the derivative test for strict increase on an interval.

## Expansion

Check the source for the vector field. Verify the solution formula without dividing by the initial horizontal coordinate. Distinguish the time-dependent preimage of a point from a fixed initial condition.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), for the planar system.
