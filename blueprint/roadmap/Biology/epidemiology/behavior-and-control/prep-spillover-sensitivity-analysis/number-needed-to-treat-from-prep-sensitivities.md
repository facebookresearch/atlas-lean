# Number needed to treat from PrEP sensitivities

This page asks how many extra person-years of PrEP in one risk group of a multigroup HIV transmission model are needed to prevent one infection in a group. The number is computed from the forward sensitivities of the model's solution to the PrEP fraction.

**Setting.** A multigroup HIV transmission model $\dot{\mathbf X} = \mathbf f(\mathbf X,\boldsymbol\theta)$ tracks susceptible and infected numbers $S_j, I_j$ in risk groups $j$ (for example MSM, high- and low-risk heterosexual females, heterosexual males). Here $\mathbf X$ is the vector of all $S_j, I_j$ and $\boldsymbol\theta$ is the vector of model parameters. The model has natural mortality $\mu$ and fraction $\varepsilon_k$ of susceptibles of group $k$ on PrEP (reducing their force of infection by a factor $1 - \varepsilon_k$ times efficacy). Ignoring disease-induced death, the incidence in group $j$ is $\lambda_j(t) = \dot I_j + \mu I_j$. Define the **forward sensitivities**

$$\sigma^k_j(t) = \frac{\partial S_j}{\partial\varepsilon_k}(t), \qquad \gamma^k_j(t) = \frac{\partial I_j}{\partial\varepsilon_k}(t),$$

so $\gamma^k_k$ is the *direct effect* of PrEP in group $k$ and $\gamma^k_j$, $j\ne k$, its *spillover* on group $j$. With $E_k = \varepsilon_kS_k$ the number of PrEP users, $\partial I_j/\partial E_k = \gamma^k_j/S_k$ and

$$\frac{\partial\lambda_j}{\partial E_k} = \frac{d}{dt}\Big[\frac{\gamma^k_j}{S_k}\Big] + \mu\,\frac{\gamma^k_j}{S_k}.$$

The sensitivities solve the linear variational system $\frac{d}{dt}\big(\partial\mathbf X/\partial\varepsilon_k\big) = D_{\mathbf X}\mathbf f\cdot\partial\mathbf X/\partial\varepsilon_k + \partial\mathbf f/\partial\varepsilon_k$ along the trajectory, with zero initial data. Here $D_{\mathbf X}\mathbf f$ is the Jacobian matrix of $\mathbf f$ with respect to $\mathbf X$. The number $T > 0$ is the time horizon.

**Proposition.** The number needed to treat over $[0,T]$, the additional person-years on PrEP in group $k$ per infection prevented in group $j$, satisfies to first order in the PrEP increment

$$\mathrm{NNT}(T) \approx \frac{-T}{\dfrac{\gamma^k_j(T)}{S_k(T)} + \mu\displaystyle\int_0^T\frac{\gamma^k_j(t)}{S_k(t)}\,dt},$$

and, when $\mu T \ll 1$ (here $\mu = 1/50$ per year against a 10-year horizon),

$$\mathrm{NNT}(T) \approx -T\,\frac{S_k(T)}{\gamma^k_j(T)}.$$

## Depends on

None.

## Proof depends on

None.

## Expansion

By definition $\mathrm{NNT} = T\Delta E_k\big/\int_0^T[\lambda_j(t,E_k^0) - \lambda_j(t,E_k^0+\Delta E_k)]\,dt$. Smooth dependence on parameters gives $\lambda_j(t,E_k^0+\Delta E_k) = \lambda_j(t,E_k^0) + \partial_{E_k}\lambda_j\,\Delta E_k + O(\Delta E_k^2)$ uniformly on $[0,T]$, so $\mathrm{NNT}\approx -T/\int_0^T\partial_{E_k}\lambda_j\,dt$. Writing $\partial_{E_k}\lambda_j = e^{-\mu t}\frac{d}{dt}\big[e^{\mu t}\gamma^k_j/S_k\big]$ and integrating by parts, with $\gamma^k_j(0) = 0$, gives the first formula; the integral term is $O(\mu T)$ relative to the boundary term. Linearization at an equilibrium cannot capture spillover, because PrEP in group $k$ acts on group $j$ only through the time-varying prevalence ratios in the forces of infection; the sensitivity system propagates exactly this indirect effect.

## Sources

- Chiara Piazzola, Salman Safdar, Alex Viguerie, Abba B. Gumel, "Analytical and numerical methods for spillover effects in prioritized PrEP for HIV prevention", arXiv (2025). Proposition 2.3 (Section 2). <https://doi.org/10.48550/arXiv.2508.08035>. Published version: Applied Mathematical Modelling 161 (2027), article 117133, <https://doi.org/10.1016/j.apm.2026.117133>; locators above refer to the arXiv version.
