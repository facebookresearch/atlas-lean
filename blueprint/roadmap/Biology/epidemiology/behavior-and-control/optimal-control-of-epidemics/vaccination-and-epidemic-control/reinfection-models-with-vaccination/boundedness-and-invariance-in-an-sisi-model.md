# Boundedness and invariance in an SISI model

This page concerns the size of the population over time in an SISI epidemic model with vaccination of recruits and reinfection of a partially protected class. It asks whether solutions that start from nonnegative states stay bounded, and which region of states they cannot leave.

**Model.** Susceptibles $S$ become primary infections $I_1$. Recovery, or vaccination of a fraction $\upsilon\in[0,1]$ of recruits, moves individuals to a partially protected class $S_1$, which can be reinfected into $I_2$ at a reduced rate factor $\delta\in[0,1]$. Both infected classes transmit equally:

$$\begin{aligned}
\dot S&=(1-\upsilon)\Lambda-\mu S-\beta S(I_1+I_2),\\
\dot I_1&=\beta S(I_1+I_2)-(\mu+\mu'+\alpha)I_1,\\
\dot S_1&=\upsilon\Lambda+\alpha(I_1+I_2)-\mu S_1-\delta\beta S_1(I_1+I_2),\\
\dot I_2&=\delta\beta S_1(I_1+I_2)-(\mu+\mu'+\alpha)I_2,
\end{aligned}$$

with recruitment $\Lambda>0$, natural mortality $\mu>0$, disease mortality $\mu'>0$, recovery rate $\alpha>0$ and transmission rate $\beta>0$. The source writes $\upsilon$ as $v$.

**Theorem.** The solution is bounded for every initial condition in $[0,\infty)^4$, and $\Omega=\{(S,I_1,S_1,I_2)\in[0,\infty)^4 : S+I_1+S_1+I_2\le\Lambda/\mu\}$ is positively invariant.

## Expansion

Derived here, not stated in the source: without the nonnegative orthant the theorem fails, since with $\Lambda=\mu=\mu'=\alpha=\beta=1$, $\delta=\frac12$ and $\upsilon=0$ the state $(2,-1,0,0)$ has $N=S+I_1+S_1+I_2=1=\Lambda/\mu$, while adding the four equations gives $N'=\Lambda-\mu N-\mu'(I_1+I_2)=1>0$ there, so the solution through it leaves $\{S+I_1+S_1+I_2\le\Lambda/\mu\}$.

## Sources

- Benny Yong, Jonathan Hoseana and Livia Owen, "Combating new COVID-19 variants in Indonesia : Is accelerating four-dose vaccinations sufficient?", *Journal of Interdisciplinary Mathematics* 28 (2025), 2491–2517, <https://doi.org/10.47974/jim-1999>; preprint arXiv:2309.00219 (2023), <https://doi.org/10.48550/arXiv.2309.00219>. Locators are those of arXiv:2309.00219v1: Theorem 1, Section 2.
