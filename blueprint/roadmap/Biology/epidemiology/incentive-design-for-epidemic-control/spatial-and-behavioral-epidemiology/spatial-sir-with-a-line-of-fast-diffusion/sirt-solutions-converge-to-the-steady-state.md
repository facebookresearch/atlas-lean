# SIRT solutions converge to the steady state

This page concerns the long-time behaviour of the SIRT road–field epidemic model, written for the cumulative numbers of infected individuals. The question is where the solution of this reduced system goes as time grows.

**Model (SIRT).** In the upper half-plane $\{(x, y) : x \in \mathbb{R}, y > 0\}$ ("the field"), infected individuals $I$ diffuse with diffusivity $d > 0$ and susceptibles $S$ do not move. On the boundary line $\{y = 0\}$ ("the road") a population of travelling infected individuals $T(t, x)$ diffuses with diffusivity $D > 0$ and exchanges with the field at rates $\nu, \mu > 0$:

$$\begin{aligned}
&\partial_t I - d\,\Delta I + \alpha I = \beta S I, \qquad \partial_t S = -\beta S I, && y > 0,\\
&-d\, \partial_y I(t, x, 0) = \mu T - \nu I(t, x, 0), \qquad \partial_t T - D\, \partial_{xx} T = \nu I(t, x, 0) - \mu T, && y = 0,
\end{aligned}$$

with $S(0, \cdot) \equiv S_0 > 0$ and nonnegative compactly supported initial infections $I_0 \not\equiv 0$, $T_0$. Here $\beta > 0$ is the transmission rate, $\alpha > 0$ is the recovery rate and $\Delta = \partial_{xx} + \partial_{yy}$ is the Laplacian. With $u = \int_0^t T\, ds$, $v = \int_0^t I\, ds$ and $f(v) = S_0(1 - e^{-\beta v}) - \alpha v$, the system becomes the reduced system

$$\partial_t u - D\, \partial_{xx} u = \nu v(t, x, 0) - \mu u + T_0, \quad \partial_t v - d\, \Delta v = f(v) + I_0, \quad -d\, \partial_y v(t, x, 0) = \mu u - \nu v(t, x, 0),$$

with initial data $(u, v)(0, \cdot) \equiv (0, 0)$. Let $(u_\infty^r, v_\infty^r)$ be the unique positive bounded stationary (time-independent) solution of the reduced system ([Unique positive bounded steady state of SIRT](unique-positive-bounded-steady-state-of-sirt.md)).

**Theorem.** The solution $(u, v)$ of the reduced system satisfies $(u, v) \to (u_\infty^r, v_\infty^r)$ locally uniformly as $t \to \infty$.

## Depends on

- [Unique positive bounded steady state of SIRT](unique-positive-bounded-steady-state-of-sirt.md)

## Proof depends on

- [Unique positive bounded steady state of SIRT](unique-positive-bounded-steady-state-of-sirt.md)

## Sources

- H. Berestycki, J.-M. Roquejoffre and L. Rossi, "Propagation of Epidemics Along Lines with Fast Diffusion", Bulletin of Mathematical Biology 83 (2021), 2, Section 3.2, Theorem 3.5, <https://doi.org/10.1007/s11538-020-00826-8> (PMC7734393).
