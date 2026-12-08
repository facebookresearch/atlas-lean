# Global stability of the disease-free equilibrium

This page concerns the long-time behaviour of the diffusive SVIR model with distributed delay, imperfect vaccine and general incidence near the state without infection. It asks for a condition on the basic reproduction number under which every solution tends to the disease-free equilibrium.

On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions, let $S,V,I$ be the densities of susceptible, vaccinated (imperfectly protected) and infected individuals at time $t$ and position $x$, governed by

$$\partial_t S - d_S\Delta S = \Lambda - S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau - (\mu+\alpha)S,$$

$$\partial_t V - d_V\Delta V = \alpha S - V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma_1+\mu)V,$$

$$\partial_t I - d_I\Delta I = S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau + V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma+\mu+c)I.$$

The recovered class does not enter these equations and is dropped. Here $\Delta$ is the Laplacian in $x$, $d_S,d_V,d_I$ are the diffusion rates, all positive, $\Lambda$ is recruitment, $\mu$ natural death, $\alpha$ vaccination rate, $1/\gamma_1$ the time to immunity after vaccination, $\gamma$ recovery, $c$ disease death, $k$ the maximum time taken to become infectious, and the delay kernel $g \ge 0$ on $[0,k]$ satisfies $\int_0^k g = 1$. The incidence functions $f,h$ are $C^1$ with $f(0) = h(0) = 0$, and the hypotheses are

- $(H_1)$ $f(I) > 0$, $h(I) > 0$ for $I > 0$;
- $(H_2)$ $f' > 0$, $h' > 0$, $f'' \le 0$, $h'' \le 0$ on $[0,\infty)$.

The disease-free equilibrium is $E_0 = (S_0,V_0,0)$ with $S_0 = \Lambda/(\mu+\alpha)$, $V_0 = \alpha\Lambda/\big((\mu+\alpha)(\gamma_1+\mu)\big)$, and

$$\mathcal R_0 = \frac{S_0 f'(0) + V_0 h'(0)}{\gamma+\mu+c}.$$

**Theorem.** Under $(H_1)$–$(H_2)$, $E_0$ is globally asymptotically stable if $\mathcal R_0 < 1$.

Theorem 3 of the source prints "globally asymptotically stable if and only if $\mathcal R_0<1$". Its proof gives only the "if" direction, and its Lyapunov functional also has nonpositive derivative at $\mathcal R_0=1$, where LaSalle's principle gives global stability of $E_0$ as well, so the printed "only if" fails at $\mathcal R_0=1$. The theorem above therefore states the sufficient condition only.

## Expansion

Concavity in $(H_2)$ gives $f(I) \le f'(0)I$ and $h(I) \le h'(0)I$, so near $E_0$ the infection term is dominated by its linearization, whose spectral bound changes sign at $\mathcal R_0 = 1$. Global stability uses a Volterra-type Lyapunov functional built from $\phi(u) = u - 1 - \ln u$, plus delay integrals of the incidence terms; Neumann boundary conditions make the diffusion contributions nonpositive after integration by parts, and LaSalle's invariance principle concludes.

## Sources

- Achraf Zinihi, Mostafa Tahiri, Moulay Rchid Sidi Ammi, "Stability analysis of a diffusive SVIR epidemic model with distributed delay, imperfect vaccine and general incidence rate", arXiv (2024). Theorem 3 (Section 5). <https://doi.org/10.48550/arXiv.2405.15478>. Published version: in Mathematical Analysis (Chapman and Hall/CRC, 2025), 344–366, <https://doi.org/10.1201/9781003530602-15>; the locator above refers to the arXiv version.
