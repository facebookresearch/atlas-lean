# Equilibria of the HIV model with viral diffusion

This page describes the steady states of an HIV model in which uninfected CD4 T cells grow logistically and only the free virus diffuses. It asks which non-negative equilibria exist on each side of the threshold $R_0 = 1$, in the plane of the burst size $N$ and the logistic rate $r$, and where their T-cell levels lie.

**Model.** On the square $\Omega_\ell = (0,\ell)^2$ with periodic boundary conditions for the virus, consider uninfected CD4 T cells $T$, infected T cells $I$ and free virus $V$:

$$\frac{\partial T}{\partial t} = \alpha - \mu_T T + rT\Big(1 - \frac{T}{T_{\max}}\Big) - \gamma VT, \qquad \frac{\partial I}{\partial t} = \gamma VT - \mu_I I, \qquad \frac{\partial V}{\partial t} = N\mu_I I - \mu_V V + d_V \Delta V.$$

Only the virus diffuses. Here $\alpha$ is the production rate of uninfected T cells. The numbers $\mu_T$, $\mu_I$ and $\mu_V$ are the death or clearance rates of uninfected cells, infected cells and virus, and $\gamma$ is the infection rate. $N$ is the number of virions produced by an infected cell, $r$ is the logistic proliferation rate, $T_{\max}$ is the T-cell level at which proliferation shuts off, and $d_V$ is the viral diffusion coefficient. The parameters $\alpha, \gamma, \mu_T, \mu_I, \mu_V, d_V$ are fixed positive numbers with $\mu_I > \mu_T$. The burst size $N > 0$ and the logistic proliferation rate $r \ge 0$ are the bifurcation parameters. $T_{\max}$ is taken large compared with every combination of the other parameters of the same dimension (in particular $T_{\max} > \alpha/\mu_T$). The net proliferation rate $r - \mu_T$ may have either sign.

**Equilibria and threshold.** Put

$$T_0(r) = \frac{r - \mu_T + \sqrt{(r - \mu_T)^2 + 4\alpha r/T_{\max}}}{2r}\, T_{\max}, \qquad R_0(N, r) = \frac{\gamma N T_0(r)}{\mu_V}.$$

The uninfected steady state is $\mathbf{X}_u = (T_u, 0, 0)$ with $T_u = T_0(r)$. The infected steady state $\mathbf{X}_i = (T_i, I_i, V_i)$ is spatially constant, with

$$T_i = \frac{\mu_V}{\gamma N}, \qquad V_i = \frac{\alpha N}{\mu_V} - \frac{\mu_T}{\gamma} + \frac{r}{\gamma}\Big(1 - \frac{\mu_V}{\gamma N T_{\max}}\Big), \qquad I_i = \frac{\mu_V}{N\mu_I}V_i.$$

Let $\mathcal{U} = \{(N,r) : R_0 < 1\}$ and $\mathcal{I} = \{(N,r) : R_0 > 1\}$.

**Theorem.** In $\mathcal{U}$ the uninfected state $\mathbf{X}_u$ is the only non-negative equilibrium; in $\mathcal{I}$ there are exactly two, $\mathbf{X}_u$ and $\mathbf{X}_i$. Moreover $0 < T_u < T_{\max}$, and $0 < T_i < T_{\max}$ in $\mathcal{I}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C.-M. Brauner, X. Fan and L. Lorenzi, "Two-dimensional stability analysis in a HIV model with quadratic logistic growth term", arXiv:1211.0136 (2012): model in Section 1; Theorem 2.1 (Section 2). <https://doi.org/10.48550/arXiv.1211.0136>. Published version: Communications on Pure and Applied Analysis 12(5) (2013), 1813–1844, <https://doi.org/10.3934/cpaa.2013.12.1813>; the locator above refers to the arXiv version.
