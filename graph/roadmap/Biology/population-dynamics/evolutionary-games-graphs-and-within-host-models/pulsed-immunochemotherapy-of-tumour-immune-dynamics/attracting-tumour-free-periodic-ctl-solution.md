# Attracting tumour-free periodic CTL solution

This page concerns the cytotoxic T lymphocyte (CTL) level at the tumour site under pulsed CTL infusion when no tumour cells are present. It asks which periodic CTL profile the tumour-free subsystem settles to, and what this gives for the full tumour–immune model.

**Model.** Let $x(t)$ be the concentration of cytotoxic T lymphocytes (CTLs) at the tumour site and $y(t)$ the number of tumour cells. Between treatments ($t \ne n\tau$),

$$\dot x = s + \frac{\rho x y}{\alpha + y} - c_1 x y - d_1 x, \qquad \dot y = r y(1 - b y) - c_2 x y,$$

and at the treatment times $t = n\tau$, $n \in \mathbb{N}$, a dose $\mu_1 > 0$ of CTLs is infused: $x(n\tau^+) = x(n\tau) + \mu_1$, $y(n\tau^+) = y(n\tau)$. All parameters are positive. Here $\tau$ is the treatment period, and $x(t^+)$ and $y(t^+)$ are the right limits of $x$ and $y$ at $t$. The parameter $s$ is the normal rate of flow of CTLs into the tumour site, $\rho$ the maximum CTL recruitment rate and $\alpha$ the steepness coefficient of recruitment. The parameter $c_1$ is the CTL death rate due to interaction with tumour cells, $d_1$ the natural death rate of CTLs, $r$ the tumour growth rate, $1/b$ the tumour carrying capacity and $c_2$ the rate at which CTLs kill tumour cells.

**Lemma.** The tumour-free subsystem $\dot x = s - d_1 x$, $x(n\tau^+) = x(n\tau) + \mu_1$ has the globally attracting positive $\tau$-periodic solution

$$x^*(t) = \frac{s}{d_1} + \left(x^*(0^+) - \frac{s}{d_1}\right)e^{-d_1(t - n\tau)}, \quad t \in (n\tau, (n+1)\tau], \qquad x^*(0^+) = \frac{s}{d_1} + \frac{\mu_1}{1 - e^{-d_1\tau}},$$

so the full system has the tumour-free periodic solution $(x^*(t), 0)$.

Here $t=0$ is a treatment time, and solutions are considered for $t\ge0$ and are left-continuous at the treatment times, so $x(n\tau)$ is the level just before the dose. Globally attracting means that every solution $x$ of the subsystem, whatever its initial value, satisfies $x(t)-x^*(t)\to0$ as $t\to\infty$.

## Sources

- L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1, <https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848.
