# Permafrost carbon decay with passive-pool transformation: exact solution and committed release

In the permafrost carbon scheme of MacDougall and Knutti, available carbon is respired at a first-order rate while passive carbon is transformed into available carbon; with no new carbon inputs and fixed positive effective respiration and transfer fractions at most one, the update has an explicit solution, the total pool never increases, and all of it is eventually released.

**Setting.** MacDougall and Knutti (2016, Section 2.1.1) model permafrost carbon density $C_p$ in a grid cell as a separate soil pool with an available fraction $A_f\in[0,1]$, destroyed only by microbial respiration

$$
R_p=\kappa_pC_pA_ff_2f_T,
$$

their Eq. (4), with decay rate constant $\kappa_p>0$ and moisture and temperature factors $f_2,f_T\ge0$. Their Eq. (5) updates the available fraction once per model time step with transformation rate constant $\kappa_{tf}>0$; it prints $A_f^{t+1}$ on the left, while its right-hand side $C_p^tA_f^t-R_p^t+\kappa_{tf}C_p^t(1-A_f^t)f_2f_T$ has units of carbon stock. Following their description of carbon moving from the passive to the available pool, this page uses the stock-balance interpretation of that right-hand side: with $X_t=C_p^tA_f^t\ge0$ the available and $Y_t=C_p^t(1-A_f^t)\ge0$ the passive stock,

$$
X_{t+1}=X_t-R_p^t+\kappa_{tf}\,Y_t\,f_2f_T,\qquad C_p^{t+1}=C_p^t-R_p^t,
$$

the second equation because respiration is the only loss, both rate constants being expressed per model time step. The fraction is recovered as $A_f^{t+1}=X_{t+1}/C_p^{t+1}$ only when $C_p^{t+1}>0$; at zero total carbon the stocks are used directly.

Assume the soil state is held fixed from step $0$ on, so $\varphi=f_2f_T>0$ is constant, that no new permafrost carbon forms (no diffusion across the permafrost table), and that $a=\kappa_p\varphi$ and $b=\kappa_{tf}\varphi$ lie in $(0,1]$.

**Theorem.** For every integer $t\ge0$, with $u=1-a$ and $w=1-b$:

(1) $Y_{t+1}=(1-b)Y_t$ and $X_{t+1}=(1-a)X_t+bY_t$, so $X_t,Y_t\ge0$, $Y_t=w^tY_0$, and

$$
X_t=u^tX_0+bY_0\,\frac{u^t-w^t}{u-w}\quad(a\neq b),\qquad X_t=u^tX_0+t\,bY_0\,u^{t-1}\quad(a=b,\ t\ge1).
$$

(2) The total pool $C_p^t=X_t+Y_t$ is nonincreasing, $C_p^{t+1}=C_p^t-aX_t$, and the cumulative release satisfies $\sum_{k=0}^{t-1}R_p^k=C_p^0-C_p^t\le C_p^0$.

(3) (committed release) $C_p^t\to0$ as $t\to\infty$, so if conditions stay fixed, the carbon still to be released after step $t$ is exactly $C_p^t$, which is positive whenever $C_p^0>0$ and $a,b<1$; the passive pool keeps feeding respiration after the initially available carbon has largely decayed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Subtracting the available-stock update from the total-pool update gives $Y_{t+1}=Y_t-\kappa_{tf}\varphi Y_t$, and Eq. (4) gives $R_p^t=aX_t$, so the available-stock update reads $X_{t+1}=(1-a)X_t+bY_t$. Nonnegativity follows by induction because $1-a,1-b\in[0,1)$. Iterating, $X_t=u^tX_0+bY_0\sum_{k=0}^{t-1}u^{t-1-k}w^k$, and the geometric sum equals $(u^t-w^t)/(u-w)$ for $u\neq w$, where $u-w=b-a$, and $tu^{t-1}$ for $u=w$ and $t\ge1$. Item 2 telescopes $C_p^{k+1}=C_p^k-R_p^k$. For item 3, $u,w\in[0,1)$, so $Y_t\to0$ and $X_t\to0$ (for $a=b$ because $tu^{t-1}\to0$). Positivity of $C_p^t$ for $a,b<1$ follows since $Y_t>0$ when $Y_0>0$ and $X_t\ge u^tX_0>0$ when $X_0>0$.

## Sources

- A. H. MacDougall and R. Knutti, Projecting the release of carbon from permafrost soils using a perturbed parameter ensemble modelling approach, Biogeosciences 13 (2016), 2123–2136, Section 2.1.1, Eqs. (4)–(5), [DOI:10.5194/bg-13-2123-2016](https://doi.org/10.5194/bg-13-2123-2016)
- E. A. G. Schuur, A. D. McGuire, C. Schädel, et al., Climate change and the permafrost carbon feedback, Nature 520 (2015), 171–179, [DOI:10.1038/nature14338](https://doi.org/10.1038/nature14338)
- A. H. MacDougall, C. A. Avis, and A. J. Weaver, Significant contribution to climate warming from the permafrost carbon feedback, Nature Geosci. 5 (2012), 719–721, [DOI:10.1038/ngeo1573](https://doi.org/10.1038/ngeo1573)
