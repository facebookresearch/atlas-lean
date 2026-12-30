# Exactly one infected HIV steady state when the principal eigenvalue is positive

This page is about the steady states of a within-host HIV model on a periodic square, with diffusing virions and a supply of target cells that varies in space. It asks which nonnegative steady states exist, besides the uninfected one, when the principal eigenvalue $\lambda_0$ of the linearized virus equation is positive.

**Model.** On the square $\Omega_\ell = (0,\ell)^2$ with periodic boundary conditions, target CD4 cells $T$, infected cells $I$ and diffusing virions $V$ satisfy

$$T_t = \alpha(x) - \gamma V T - \mu_T T, \qquad I_t = \gamma V T - \mu_I I, \qquad V_t = N\mu_I I - \mu_V V + d_V \Delta V,$$

where $\Delta$ is the Laplacian in $x$, the supply of target cells $\alpha(x) > 0$ varies in space (e.g. lymphoid tissue) and is piecewise continuous and $\ell$-periodic in each variable, $\gamma$ is the infection rate, $N$ the burst size, $\mu_T, \mu_I > 0$ the death rates of $T$ and $I$, $\mu_V > 0$ the clearance rate of $V$, and $d_V > 0$ the diffusion coefficient of the virions. A steady state is a time-independent solution $(T, I, V)$ of these equations; it is nonnegative when its three components are nonnegative. The uninfected state $(T_u, I_u, V_u) = (\alpha/\mu_T, 0, 0)$ is always a nonnegative steady state. The **heterogeneous reproductive ratio** is

$$R_0(x) = \frac{\gamma N \alpha(x)}{\mu_T \mu_V}.$$

Let $\lambda_0$ be the largest eigenvalue of the periodic operator $d_V \Delta + \mu_V (R_0(x) - 1)$, the linearization at $V \equiv 0$ of the steady-state equation

$$d_V \Delta V - \mu_V V = -\mu_T \mu_V R_0(x)\,\frac{V}{\gamma V + \mu_T}.$$

If $R_0$ is constant, $\lambda_0 = \mu_V(R_0 - 1)$. Here $\overline{\Omega_\ell} = [0,\ell]^2$ is the closed square.

**Theorem.** If $\lambda_0 > 0$ there is exactly one more, an infected steady state $(T_i, I_i, V_i)$ with all components positive on $\overline{\Omega_\ell}$ and

$$T_i = \frac{\alpha}{\gamma V_i + \mu_T}, \qquad I_i = \frac{\gamma \alpha V_i}{\mu_I(\gamma V_i + \mu_T)}$$

(so $(T_u, I_u, V_u)$ and $(T_i, I_i, V_i)$ are the only nonnegative steady states).

## Remarks

The source's claims beyond the statement above. Introduction and Section 2 (numerical illustration of the steady states): sites where $R_0(x) < 1$ are sinks and sites where $R_0(x) > 1$ are sources, and infection persists when the sources make $\lambda_0$ positive even though sinks cover much of the tissue. In the source's $40\times 40$ grid with $0.1 \le R_0(x) \le 5$, sources on $26\%$ of the sites give $\lambda_0 = -1.70$ and only the uninfected state, while sources on half of the sites give $\lambda_0 = 4.30$ and a positive infected steady state.

## Sources

- C.-M. Brauner, Danaelle Jolly, Luca Lorenzi, Rodolphe Thiébaut, "Heterogeneous Viral Environment in a HIV Spatial Model", arXiv (2009). Sections 1–2 (model, $R_0(x)$, $\lambda_0$), Theorem 2.4. <https://doi.org/10.48550/arXiv.0905.2023>. Published version: Discrete and Continuous Dynamical Systems - B 15(3) (2011), 545–572, <https://doi.org/10.3934/dcdsb.2011.15.545>; the locator above refers to the arXiv version.
