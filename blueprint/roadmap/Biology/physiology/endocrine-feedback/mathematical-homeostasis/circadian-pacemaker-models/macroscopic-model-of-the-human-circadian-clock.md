# Macroscopic model of the human circadian clock

The macroscopic model describes the human circadian clock by two variables of a population of clock neurons, their collective amplitude $R$ and mean phase $\psi$. It is driven by a processed light signal, and its terms are obtained from a microscopic model of noisy, heterogeneous, light-sensitive phase oscillators by a moment closure.

**Definition.** Let $L(t)\ge0$ be the light level. The processed light input $B(t)$ is given by

$$\frac{dn}{dt}=60\bigl[\alpha(L)(1-n)-\delta n\bigr],\qquad \alpha(L)=\frac{\alpha_0L^p}{L^p+I_0},\qquad B(t)=G\,(1-n)\,\alpha(L),$$

with constants $\alpha_0,\delta,G,I_0,p>0$. With the noise strength $D\ge0$, the width $\gamma>0$ of the frequency distribution, coupling $K$ and $\beta$, median frequency $\omega_0$, and light-response constants $\sigma,A_1,A_2,\beta_{L1},\beta_{L2}$, the *single-population macroscopic model* is

$$\dot R=-(D+\gamma)R+\frac K2\cos\beta\,R(1-R^4)+L_R(R,\psi),\qquad \dot\psi=\omega_0+\frac K2\sin\beta\,(1+R^4)+L_\psi(R,\psi),$$

$$L_R=\frac{A_1}2B(t)(1-R^4)\cos(\psi+\beta_{L1})+\frac{A_2}2B(t)R(1-R^8)\cos(2\psi+\beta_{L2}),$$

$$L_\psi=\sigma B(t)-\frac{A_1}2B(t)\Bigl(\frac1R+R^3\Bigr)\sin(\psi+\beta_{L1})-\frac{A_2}2B(t)(1+R^8)\sin(2\psi+\beta_{L2}),$$

for $0<R\le1$, where $Z_1=Re^{i\psi}$ is the first order parameter of the population. Solutions are considered only on the maximal time interval on which $R>0$ (a restriction this page makes; see Expansion).

## Context

The microscopic model behind it is $N$ all-to-all coupled phase oscillators

$$\dot\varphi_i=\omega_i+\sqrt D\,\eta_i(t)+\frac KN\sum_{j=1}^N\sin(\varphi_j-\varphi_i+\beta)+B(t)Q(\varphi_i),\qquad Q(\varphi)=\sigma-A_1\sin(\varphi+\beta_{L1})-A_2\sin(2\varphi+\beta_{L2}),$$

with white noise $\eta_i$ ($\langle\eta_i\rangle=0$, $\langle\eta_i(t)\eta_j(t')\rangle=2\delta(t-t')\delta_{ij}$) and Lorentzian frequencies of median $\omega_0$ and width $\gamma$. For the order parameters $Z_n=\frac1N\sum_je^{in\varphi_j}$, the amplitude closure is $Z_n=|Z_1|^{n^2-n}Z_1^n$, equivalently $R_n=R_1^{n^2}$ and $\psi_n=n\psi_1$. This is the form explicitly stated in Hannay et al. (2020); the 2019 text prints $Z_n=Z_1^{n^2}$, which, read as a complex power, would instead give phase $n^2\psi_1$. The model equations on this page are those of the 2019 Figure 1, not a consequence of that literal complex-power formula. They also retain the phase-only $\sigma B$ contribution of the microscopic $Q$: the real $\sigma B$ printed in the 2019 coefficient (7b) does not reproduce Figure 1. The closure is an approximation for mostly synchronized populations, not an exact consequence of the microscopic model. The source also gives a two-population version (ventral and dorsal clusters, light acting on the ventral one). The fits to human data and the comparisons with the van der Pol model are empirical.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source states $R\in[0,1]$, but $L_\psi$ contains $1/R$, so the equations are defined only for $R>0$. At $R=0$ the phase is undefined, and the source does not discuss that boundary; this page states the model on $0<R\le1$. The signs of the coupling and light constants are left as the source leaves them, as fitted parameters. The condition $D\ge0$ is this page's restriction, consistent with the source's microscopic model, in which the noise enters with $\sqrt D$. The set $R\le1$ is forward invariant when $D+\gamma>0$, since at $R=1$ every coupling and light term vanishes and $\dot R=-(D+\gamma)$; positivity of $R$ is not assumed to be forward invariant. At fixed phase, $\dot R\to\frac{A_1}{2}B(t)\cos(\psi+\beta_{L1})$ as $R\to0^+$, and this radial-rate limit can be negative. No continuation through $R=0$ is asserted; the page restricts solutions to their maximal interval with $R>0$.

## Sources

- K. M. Hannay, V. Booth and D. B. Forger, "Macroscopic Models for Human Circadian Rhythms", *Journal of Biological Rhythms* 34(6) (2019) 658–671, <https://doi.org/10.1177/0748730419878298>; published article read in its public-access repository PDF at <https://par.nsf.gov/servlets/purl/10173129>: Results, "Derivation of a macroscopic model", Eqs. (3)–(7) and Figure 1 (the single-population model), read in the page image; "Two-population model" and Figure 2. The literal complex-power closure and the coefficient in (7b) are not adopted; the Context records their discrepancies with Figure 1.
- K. M. Hannay, D. B. Forger and V. Booth, "Seasonality and light phase-resetting in the mammalian circadian rhythm", *Scientific Reports* 10 (2020), 19506, <https://doi.org/10.1038/s41598-020-74002-2>; published article at <https://pmc.ncbi.nlm.nih.gov/articles/PMC7658258/>, "Macroscopic model": the explicitly stated $m^2$ closure $Z_m=|Z_1|^{m^2-m}Z_1^m$, with $R_m=R_1^{m^2}$ and $\psi_m=m\psi_1$, read in the retained original article markup.
