# CTL dose threshold for tumour-free stability

This page concerns the local stability of the tumour-free periodic solution of a tumour–immune model in which cytotoxic T lymphocytes (CTLs) are infused in pulses of fixed size at a fixed period. It asks how large each CTL dose must be for small tumours near this solution to be cleared.

**Model.** Let $x(t)$ be the concentration of cytotoxic T lymphocytes (CTLs) at the tumour site and $y(t)$ the number of tumour cells. Between treatments ($t \ne n\tau$),

$$\dot x = s + \frac{\rho x y}{\alpha + y} - c_1 x y - d_1 x, \qquad \dot y = r y(1 - b y) - c_2 x y,$$

and at the treatment times $t = n\tau$, $n \in \mathbb{N}$, a dose $\mu_1 > 0$ of CTLs is infused: $x(n\tau^+) = x(n\tau) + \mu_1$, $y(n\tau^+) = y(n\tau)$. All parameters are positive. Here $\tau$ is the treatment period, and $x(t^+)$ and $y(t^+)$ are the right limits of $x$ and $y$ at $t$. The parameter $s$ is the normal rate of flow of CTLs into the tumour site, $\rho$ the maximum CTL recruitment rate and $\alpha$ the steepness coefficient of recruitment. The parameter $c_1$ is the CTL death rate due to interaction with tumour cells, $d_1$ the natural death rate of CTLs, $r$ the tumour growth rate, $1/b$ the tumour carrying capacity and $c_2$ the rate at which CTLs kill tumour cells.

**Tumour-free solution.** Let $x^*(t)$ be the $\tau$-periodic CTL profile

$$x^*(t) = \frac{s}{d_1} + \left(x^*(0^+) - \frac{s}{d_1}\right)e^{-d_1(t - n\tau)}, \quad t \in (n\tau, (n+1)\tau], \qquad x^*(0^+) = \frac{s}{d_1} + \frac{\mu_1}{1 - e^{-d_1\tau}},$$

so that $(x^*(t), 0)$ is the tumour-free periodic solution of the model (see [Attracting tumour-free periodic CTL solution](attracting-tumour-free-periodic-ctl-solution.md)).

**Theorem.** The tumour-free periodic solution $(x^*(t), 0)$ is locally asymptotically stable if

$$\mu_1 > \mu_1^c := \frac{(r d_1 - c_2 s)\,\tau}{c_2},$$

and unstable if $\mu_1 < \mu_1^c$.

## Expansion

Linearising at $(x^*(t), 0)$ gives a triangular system whose tumour component obeys $\dot v_2 = (r - c_2 x^*(t)) v_2$, and the impulses act as the identity on the perturbation. The monodromy matrix over one period therefore has eigenvalues $e^{-d_1\tau} < 1$ and $e^{G}$ with

$$G = \int_0^\tau \big(r - c_2 x^*(t)\big)\,dt = r\tau - \frac{c_2 s\tau}{d_1} - \frac{c_2\mu_1}{d_1},$$

using $\int_0^\tau x^*(t)\,dt = (s\tau + \mu_1)/d_1$ (each pulse of size $\mu_1$ decays at rate $d_1$). By Floquet theory for impulsive systems the orbit is stable exactly when $G < 0$, which is the threshold condition. The threshold is the dose at which the period-averaged CTL level $(s\tau + \mu_1)/(d_1\tau)$ equals $r/c_2$, the CTL level at which killing balances the tumour's maximal per-capita growth rate; when $c_2 s > r d_1$ the natural CTL supply alone clears the tumour and $\mu_1^c < 0$.

## Sources

- L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in Medicine (2016) 6260474, Theorem 2 (Eq. (7)) and Remark 3, <https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848.
