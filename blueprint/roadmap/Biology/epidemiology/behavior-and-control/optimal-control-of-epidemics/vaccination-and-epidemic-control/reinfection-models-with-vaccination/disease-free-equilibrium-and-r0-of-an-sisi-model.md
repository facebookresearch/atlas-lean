# Disease-free equilibrium and R0 of an SISI model

This page concerns the infection-free state of an SISI epidemic model with vaccination of recruits and reinfection of a partially protected class. It asks where this state lies, and which threshold quantity, the basic reproduction number $\mathcal R_0$, decides whether the state is locally stable.

**Model.** Susceptibles $S$ become primary infections $I_1$. Recovery, or vaccination of a fraction $\upsilon\in[0,1]$ of recruits, moves individuals to a partially protected class $S_1$, which can be reinfected into $I_2$ at a reduced rate factor $\delta\in[0,1]$. Both infected classes transmit equally:

$$\begin{aligned}
\dot S&=(1-\upsilon)\Lambda-\mu S-\beta S(I_1+I_2),\\
\dot I_1&=\beta S(I_1+I_2)-(\mu+\mu'+\alpha)I_1,\\
\dot S_1&=\upsilon\Lambda+\alpha(I_1+I_2)-\mu S_1-\delta\beta S_1(I_1+I_2),\\
\dot I_2&=\delta\beta S_1(I_1+I_2)-(\mu+\mu'+\alpha)I_2,
\end{aligned}$$

with recruitment $\Lambda>0$, natural mortality $\mu>0$, disease mortality $\mu'>0$, recovery rate $\alpha>0$ and transmission rate $\beta>0$. The source writes $\upsilon$ as $v$.

**Theorem.** There is a unique disease-free equilibrium $e^{(0)}=\big((1-\upsilon)\Lambda/\mu,\,0,\,\upsilon\Lambda/\mu,\,0\big)$. It is locally asymptotically stable if $\mathcal R_0<1$ and unstable if $\mathcal R_0>1$, where

$$\mathcal R_0=\frac{\Lambda\beta\,(\delta\upsilon+1-\upsilon)}{\mu(\mu+\mu'+\alpha)} .$$

## Proof sketch

At the disease-free state an infective meets susceptibles of density $(1-\upsilon)\Lambda/\mu$ with full susceptibility and vaccinated individuals of density $\upsilon\Lambda/\mu$ with susceptibility $\delta$. It stays infectious for mean time $1/(\mu+\mu'+\alpha)$, which gives $\mathcal R_0$. The Jacobian at $e^{(0)}$ has eigenvalues $-\mu$ (twice), $-(\mu+\mu'+\alpha)$, and $\Lambda\beta(\delta\upsilon+1-\upsilon)/\mu-(\mu+\mu'+\alpha)$, whose sign is that of $\mathcal R_0-1$. Vaccination lowers $\mathcal R_0$ only through the factor $1-\upsilon(1-\delta)$. If vaccine protection against a new variant is weak ($\delta$ near $1$), accelerating vaccination alone cannot push $\mathcal R_0$ below $1$. The critical vaccination coverage is $\upsilon^*=\big(1-\mu(\mu+\mu'+\alpha)/(\Lambda\beta)\big)/(1-\delta)$, which exceeds $1$ when $\delta$ is close to $1$.

## Sources

- Benny Yong, Jonathan Hoseana and Livia Owen, "Combating new COVID-19 variants in Indonesia : Is accelerating four-dose vaccinations sufficient?", *Journal of Interdisciplinary Mathematics* 28 (2025), 2491–2517, <https://doi.org/10.47974/jim-1999>; preprint arXiv:2309.00219 (2023), <https://doi.org/10.48550/arXiv.2309.00219>. Locators are those of arXiv:2309.00219v1: Theorem 2 with the formula for $\mathcal R_0$, Section 3.1.
