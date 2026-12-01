# Household choice of child quantity and quality

A member $i$ of generation $t$ has one unit of time, potential income $z^i_t = w_th^i_t > 0$, a subsistence level $\tilde c > 0$, a time cost $\tau > 0$
per child, a weight $\gamma \in (0, 1)$ on children and a valuation of child quality $\beta^i \in (0, 1]$. Children's human capital is
$h^i_{t+1} = h(e^i_{t+1}, g_{t+1})$, where $e^i_{t+1} \ge 0$ is time invested in each child's education, $g_{t+1} \ge 0$ the rate of technological progress,
and $h$ is twice continuously differentiable, increasing and strictly concave in $e$, decreasing and strictly convex in $g$, with $h_{eg} > 0$,
$h(0, 0) = 1$ and $\lim_{g\to\infty}h(0, g) = 0$. The parent chooses the number of children $n^i_t \ge 0$ and $e^i_{t+1}$ to maximize

$$(1-\gamma)\ln\bigl(z^i_t[1 - n^i_t(\tau + e^i_{t+1})]\bigr) + \gamma\bigl[\ln n^i_t + \beta^i\ln h(e^i_{t+1}, g_{t+1})\bigr]$$

subject to $z^i_t[1 - n^i_t(\tau + e^i_{t+1})] \ge \tilde c$. Write $G(e, g; \beta) = \beta h_e(e, g) - h(e, g)/(\tau + e)$, the net marginal benefit of quality
over quantity, and $H(e, g; \beta) = (\tau + e)G(e, g; \beta) = \beta(\tau + e)h_e(e, g) - h(e, g)$. Since $h$ is increasing and strictly concave in $e$, $h_e$ is
strictly decreasing in $e$ and so $h_e > 0$ (a zero of $h_e$ would make $h$ decrease beyond it), and $h_{ee} \le 0$; likewise $h_g < 0$, as $h$ is decreasing and
strictly convex in $g$. Then, for all $g \ge 0$ and $e \ge 0$,

$$G_g = \beta h_{eg} - \frac{h_g}{\tau + e} > 0,\qquad G_\beta = h_e > 0,\qquad H_e = \beta(\tau + e)h_{ee} - (1 - \beta)h_e,$$

using $h_{eg} > 0$ and $h_g < 0$; for $\beta < 1$, $H_e \le -(1 - \beta)h_e < 0$. So for $\beta < 1$, as $\tau + e > 0$, $G$ has the sign of $H$, which is strictly
decreasing in $e$: $G$ changes sign at most once, from positive to negative, and at a root $G_e = H_e/(\tau + e) < 0$. (The source states $G_e < 0$ for all $e, g \ge 0$; that does not follow from these properties of $h$, and
the page does not use it.)

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Sections II.C–II.D: equations (6)–(7) and (9).
