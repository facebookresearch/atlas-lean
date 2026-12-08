# Unique positive bounded steady state of SIRT

This page concerns the stationary problem of the SIRT road–field epidemic model after its reduction to cumulative numbers of infected individuals. The question is how many positive bounded steady states the reduced system has.

**Model (SIRT).** In the upper half-plane $\{(x, y) : x \in \mathbb{R}, y > 0\}$ ("the field"), infected individuals $I$ diffuse with diffusivity $d > 0$ and susceptibles $S$ do not move. On the boundary line $\{y = 0\}$ ("the road") a population of travelling infected individuals $T(t, x)$ diffuses with diffusivity $D > 0$ and exchanges with the field at rates $\nu, \mu > 0$:

$$\begin{aligned}
&\partial_t I - d\,\Delta I + \alpha I = \beta S I, \qquad \partial_t S = -\beta S I, && y > 0,\\
&-d\, \partial_y I(t, x, 0) = \mu T - \nu I(t, x, 0), \qquad \partial_t T - D\, \partial_{xx} T = \nu I(t, x, 0) - \mu T, && y = 0,
\end{aligned}$$

with $S(0, \cdot) \equiv S_0 > 0$ and nonnegative compactly supported initial infections $I_0 \not\equiv 0$, $T_0$. Here $\beta > 0$ is the transmission rate, $\alpha > 0$ is the recovery rate and $\Delta = \partial_{xx} + \partial_{yy}$ is the Laplacian. At each time and each point $x$, the road gives $\mu T$ individuals to the field and receives $\nu I(t, x, 0)$ individuals from it. With $u = \int_0^t T\, ds$, $v = \int_0^t I\, ds$ and $f(v) = S_0(1 - e^{-\beta v}) - \alpha v$, the system becomes the reduced system

$$\partial_t u - D\, \partial_{xx} u = \nu v(t, x, 0) - \mu u + T_0, \quad \partial_t v - d\, \Delta v = f(v) + I_0, \quad -d\, \partial_y v(t, x, 0) = \mu u - \nu v(t, x, 0).$$

A stationary solution of the reduced system is a pair $(u(x), v(x, y))$ that does not depend on $t$ and satisfies

$$-D\, u'' = \nu v(x, 0) - \mu u + T_0, \quad -d\, \Delta v = f(v) + I_0 \ (y > 0), \quad -d\, \partial_y v(x, 0) = \mu u - \nu v(x, 0).$$

It is positive when both $u$ and $v$ are positive, and bounded when both are bounded.

**Theorem.** The reduced system has a unique positive bounded stationary solution $(u_\infty^r, v_\infty^r)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Berestycki, J.-M. Roquejoffre and L. Rossi, "Propagation of Epidemics Along Lines with Fast Diffusion", Bulletin of Mathematical Biology 83 (2021), 2, Section 3.2, Theorem 3.4, <https://doi.org/10.1007/s11538-020-00826-8> (PMC7734393).
