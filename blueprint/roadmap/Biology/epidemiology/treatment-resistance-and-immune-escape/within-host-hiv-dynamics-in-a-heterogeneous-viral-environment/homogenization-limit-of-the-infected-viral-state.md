# Homogenization limit of the infected viral state

This page is about a within-host HIV model on a periodic square whose tissue is made of sinks and sources that alternate on a fine scale $\varepsilon$. It asks what happens to the infected viral steady state as the scale of the alternation goes to zero.

**Model.** On the square $\Omega_\ell = (0,\ell)^2$ with periodic boundary conditions, target CD4 cells $T$, infected cells $I$ and diffusing virions $V$ satisfy

$$T_t = \alpha(x) - \gamma V T - \mu_T T, \qquad I_t = \gamma V T - \mu_I I, \qquad V_t = N\mu_I I - \mu_V V + d_V \Delta V,$$

where $\Delta$ is the Laplacian in $x$, the supply of target cells $\alpha(x) > 0$ varies in space and is piecewise continuous and $\ell$-periodic in each variable, $\gamma$ is the infection rate, $N$ the burst size, $\mu_T, \mu_I > 0$ the death rates of $T$ and $I$, $\mu_V > 0$ the clearance rate of $V$, and $d_V > 0$ the diffusion coefficient of the virions. The **heterogeneous reproductive ratio** is

$$R_0(x) = \frac{\gamma N \alpha(x)}{\mu_T \mu_V},$$

and the viral component $V$ of a steady state solves, with periodic boundary conditions,

$$d_V \Delta V - \mu_V V = -\mu_T \mu_V R_0(x)\,\frac{V}{\gamma V + \mu_T}.$$

For a positive integer $k$, let $\varepsilon = \ell/k$, so that $\Omega_\ell$ is divided into $k^2$ periodic squares of side $\varepsilon$. The reproductive ratio is taken to be $R_0^\varepsilon$, defined below; the infected viral steady state $V^\varepsilon$ is a positive periodic solution of the equation above with $R_0^\varepsilon$ in place of $R_0(x)$. The cell mean of a profile $R_0(y)$ with period $1$ in each variable is $\mathcal M_y(R_0) = \int_{(0,1)^2} R_0(y)\,dy$. $H^1$ is the Sobolev space of square-integrable functions on $\Omega_\ell$ with square-integrable first derivatives, and uniform convergence is on the closed square $\overline{\Omega_\ell} = [0,\ell]^2$.

**Theorem.** Let $R_0^\varepsilon(x) = R_0(x/\varepsilon)$ for a fixed piecewise continuous profile $R_0$, periodic with period $1$ in each variable, with cell mean $\mathcal M_y(R_0) > 1$. Then for small $\varepsilon$ the infected viral steady state $V^\varepsilon$ exists and, as $\varepsilon \to 0$,
$$V^\varepsilon \to V^0 = \frac{\mu_T}{\gamma}\big(\mathcal M_y(R_0) - 1\big)$$
in $H^1$ and uniformly.

## Expansion

In the homogenization limit the semilinear equation converges to its cell-averaged constant-coefficient version, whose positive root is $V^0$.

## Sources

- C.-M. Brauner, Danaelle Jolly, Luca Lorenzi, Rodolphe Thiébaut, "Heterogeneous Viral Environment in a HIV Spatial Model", arXiv (2009). Theorem 5.3. <https://doi.org/10.48550/arXiv.0905.2023>. Published version: Discrete and Continuous Dynamical Systems - B 15(3) (2011), 545–572, <https://doi.org/10.3934/dcdsb.2011.15.545>; the locator above refers to the arXiv version.
