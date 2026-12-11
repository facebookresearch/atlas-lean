# Canonical three-equation New Keynesian DSGE system

The canonical log-linearized three-equation New Keynesian model combines an intertemporal dynamic IS curve, the New Keynesian Phillips curve, and a Taylor-type nominal interest-rate rule into a two-dimensional purely forward-looking rational expectations system.

Given structural parameters $\beta \in (0, 1)$, $\sigma > 0$ (inverse intertemporal elasticity of substitution), $\kappa > 0$ (Phillips-curve slope), policy reaction coefficients $\phi_\pi \ge 0$ and $\phi_x \ge 0$, and uniformly bounded exogenous disturbances $z_t = (r_t^n, u_t, \nu_t)^\top$ (natural real rate, cost-push shock, monetary-policy shock), the three-equation New Keynesian system in output gap $x_t$, inflation $\pi_t$, and nominal rate $i_t$ is:

$$
x_t = \mathbb{E}_t[x_{t+1}] - \sigma^{-1} \bigl(i_t - \mathbb{E}_t[\pi_{t+1}] - r_t^n\bigr),
$$

$$
\pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \kappa x_t + u_t,
$$

$$
i_t = \phi_\pi \pi_t + \phi_x x_t + \nu_t.
$$

Eliminating $i_t$ casts $(x_t, \pi_t)^\top$ into the canonical purely forward-looking [linear rational expectations system](linear-rational-expectations-system.md) ($n_1 = 0$, $n_2 = 2$)

$$
\begin{pmatrix} \mathbb{E}_t[x_{t+1}] \\ \mathbb{E}_t[\pi_{t+1}] \end{pmatrix} = A \begin{pmatrix} x_t \\ \pi_t \end{pmatrix} + B z_t,
$$

where the $2 \times 2$ transition matrix $A$ and $2 \times 3$ shock-loading matrix $B$ are

$$
A = \begin{pmatrix} 1 + \sigma^{-1}\phi_x + \kappa (\sigma\beta)^{-1} & \sigma^{-1}(\phi_\pi - \beta^{-1}) \\ -\kappa \beta^{-1} & \beta^{-1} \end{pmatrix}, \qquad B = \begin{pmatrix} -\sigma^{-1} & (\sigma\beta)^{-1} & \sigma^{-1} \\ 0 & -\beta^{-1} & 0 \end{pmatrix}.
$$

## Depends on

- [Linear rational expectations difference system](linear-rational-expectations-system.md)
- [Calvo staggered pricing and the New Keynesian Phillips curve](calvo-staggered-pricing-and-nkpc.md)

## Proof depends on

- [Consumption Euler equation at an interior optimum](../../two-period-consumption-and-the-euler-equation/euler-equation.md)
- [Calvo staggered pricing and the New Keynesian Phillips curve](calvo-staggered-pricing-and-nkpc.md)

## Sources

- Richard Clarida, Jordi Galí, and Mark Gertler, "The Science of Monetary Policy: A New Keynesian Perspective", *Journal of Economic Literature* 37(4):1661–1707, 1999, [doi:10.1257/jel.37.4.1661](https://doi.org/10.1257/jel.37.4.1661), Section 2 (Equations (2.1)–(2.2), pp. 1665–1667).
- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary Policy*, Princeton University Press, 2003, [doi:10.2307/j.ctv30pnvmf](https://doi.org/10.2307/j.ctv30pnvmf), Chapter 4, Section 2.2 (pp. 252–256).
- James Bullard and Kaushik Mitra, "Learning about monetary policy rules", *Journal of Monetary Economics* 49(6):1105–1129, 2002, [doi:10.1016/S0304-3932(02)00144-7](https://doi.org/10.1016/S0304-3932(02)00144-7), Section 2 (Equations (1)–(3), pp. 1107–1109).
