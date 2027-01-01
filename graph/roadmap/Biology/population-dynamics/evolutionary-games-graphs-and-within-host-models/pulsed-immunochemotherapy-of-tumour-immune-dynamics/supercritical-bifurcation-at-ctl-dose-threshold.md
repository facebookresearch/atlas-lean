# Supercritical bifurcation at CTL dose threshold

This page concerns a tumour–immune model in which cytotoxic T lymphocytes (CTLs) are infused in pulses of fixed size at a fixed period. It asks what kind of periodic solution with tumour cells present appears when the CTL dose passes through the critical dose $\mu_1^c$.

**Model.** Let $x(t)$ be the concentration of cytotoxic T lymphocytes (CTLs) at the tumour site and $y(t)$ the number of tumour cells. Between treatments ($t \ne n\tau$),

$$\dot x = s + \frac{\rho x y}{\alpha + y} - c_1 x y - d_1 x, \qquad \dot y = r y(1 - b y) - c_2 x y,$$

and at the treatment times $t = n\tau$, $n \in \mathbb{N}$, a dose $\mu_1 > 0$ of CTLs is infused: $x(n\tau^+) = x(n\tau) + \mu_1$, $y(n\tau^+) = y(n\tau)$. All parameters are positive. Here $\tau$ is the treatment period, and $x(t^+)$ and $y(t^+)$ are the right limits of $x$ and $y$ at $t$. The parameter $s$ is the normal rate of flow of CTLs into the tumour site, $\rho$ the maximum CTL recruitment rate and $\alpha$ the steepness coefficient of recruitment. The parameter $c_1$ is the CTL death rate due to interaction with tumour cells, $d_1$ the natural death rate of CTLs, $r$ the tumour growth rate, $1/b$ the tumour carrying capacity and $c_2$ the rate at which CTLs kill tumour cells.

**Critical dose.** The critical CTL dose is

$$\mu_1^c := \frac{(r d_1 - c_2 s)\,\tau}{c_2}.$$

**Theorem.** At $\mu_1=\mu_1^c$ a supercritical bifurcation occurs, in the sense that there is $\bar\varepsilon>0$ such that for every $0<\varepsilon_1<\bar\varepsilon$ the model has a stable positive nontrivial periodic solution of period $\tau+\varepsilon_1$.

## Sources

- L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in Medicine (2016) 6260474, Section 2.1, system (2), Eq. (7), Theorem 4, <https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848.
