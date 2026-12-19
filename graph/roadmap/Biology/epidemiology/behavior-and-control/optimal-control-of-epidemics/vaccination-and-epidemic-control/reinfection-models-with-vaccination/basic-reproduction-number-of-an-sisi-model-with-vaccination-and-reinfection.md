# Basic reproduction number of an SISI model with vaccination and reinfection

**Model.** Susceptibles $S$ become primary infections $I_1$. Recovery, or vaccination of a fraction $\upsilon$ of recruits, moves individuals to a partially protected class $S_1$, which can be reinfected into $I_2$ at a reduced rate factor $\delta\in[0,1]$. Both infected classes transmit equally:

$$\begin{aligned}
\dot S&=(1-\upsilon)\Lambda-\mu S-\beta S(I_1+I_2),\\
\dot I_1&=\beta S(I_1+I_2)-(\mu+\mu'+\alpha)I_1,\\
\dot S_1&=\upsilon\Lambda+\alpha(I_1+I_2)-\mu S_1-\delta\beta S_1(I_1+I_2),\\
\dot I_2&=\delta\beta S_1(I_1+I_2)-(\mu+\mu'+\alpha)I_2,
\end{aligned}$$

with recruitment $\Lambda>0$, natural mortality $\mu>0$, disease mortality $\mu'>0$, recovery rate $\alpha>0$ and transmission rate $\beta>0$.

**Theorem.**

1. The solution is bounded for every initial condition in $[0,\infty)^4$, and $\Omega=\{(S,I_1,S_1,I_2)\in[0,\infty)^4 : S+I_1+S_1+I_2\le\Lambda/\mu\}$ is positively invariant.
2. There is a unique disease-free equilibrium $e^{(0)}=\big((1-\upsilon)\Lambda/\mu,\,0,\,\upsilon\Lambda/\mu,\,0\big)$. It is locally asymptotically stable if $\mathcal R_0<1$ and unstable if $\mathcal R_0>1$, where

$$\mathcal R_0=\frac{\Lambda\beta\,(\delta\upsilon+1-\upsilon)}{\mu(\mu+\mu'+\alpha)} .$$

3. There is an endemic equilibrium, one whose total infected level $I^{(1)}=I_1^{(1)}+I_2^{(1)}$ is positive, if and only if $\mathcal R_0>1$, and it is then unique: $e^{(1)}$, given explicitly in terms of $I^{(1)}$.

## Remarks

The source takes $\delta\in[0,1]$ and $\upsilon\in[0,1]$, written $v$ there (Section 2). Its Theorem 3 states that model (2) has exactly one positive endemic equilibrium $\mathbf e^{(1)} = (S^{(1)}, I_1^{(1)}, S_1^{(1)}, I_2^{(1)})$, with the components it gives there and $I^{(1)} = I_1^{(1)} + I_2^{(1)} > 0$, precisely when $\mathcal R_0 > 1$; before it, for $\mathcal R_0 = 1$, it infers from $I = 0$ or $I = -\mathcal B/\mathcal A < 0$ that there is no positive endemic equilibrium (Section 3.2).

## Proof sketch

At the disease-free state an infective meets susceptibles of density $(1-\upsilon)\Lambda/\mu$ with full susceptibility and vaccinated individuals of density $\upsilon\Lambda/\mu$ with susceptibility $\delta$. It stays infectious for mean time $1/(\mu+\mu'+\alpha)$, which gives $\mathcal R_0$. The Jacobian at $e^{(0)}$ has eigenvalues $-\mu$ (twice), $-(\mu+\mu'+\alpha)$, and $\Lambda\beta(\delta\upsilon+1-\upsilon)/\mu-(\mu+\mu'+\alpha)$, whose sign is that of $\mathcal R_0-1$. Vaccination lowers $\mathcal R_0$ only through the factor $1-\upsilon(1-\delta)$. If vaccine protection against a new variant is weak ($\delta$ near $1$), accelerating vaccination alone cannot push $\mathcal R_0$ below $1$. The critical vaccination coverage is $\upsilon^*=\big(1-\mu(\mu+\mu'+\alpha)/(\Lambda\beta)\big)/(1-\delta)$, which exceeds $1$ when $\delta$ is close to $1$.

## Expansion

Derived here, not stated in the source: without the nonnegative orthant item 1 fails, since with $\Lambda=\mu=\mu'=\alpha=\beta=1$, $\delta=\frac12$ and $\upsilon=0$ the state $(2,-1,0,0)$ has $N=S+I_1+S_1+I_2=1=\Lambda/\mu$, while adding the four equations gives $N'=\Lambda-\mu N-\mu'(I_1+I_2)=1>0$ there, so the solution through it leaves $\{S+I_1+S_1+I_2\le\Lambda/\mu\}$. The entries of $e^{(1)}$ need not all be positive. With $\Lambda=\mu=\mu'=\alpha=1$ and $\beta=10$, $\mathcal R_0=\frac{10}{3}(\delta\upsilon+1-\upsilon)$; for $\delta=\upsilon=0$ the endemic equilibrium is $\big(\frac{3}{10},\frac{7}{30},\frac{7}{30},0\big)$, and for $\delta=\upsilon=1$ it is $\big(0,0,\frac{3}{10},\frac{7}{20}\big)$, both with $\mathcal R_0=\frac{10}{3}$. In general $S^{(1)}=I_1^{(1)}=0$ when $\upsilon=1$, and $I_2^{(1)}=0$ when $\delta=0$.

## Sources

- Benny Yong, Jonathan Hoseana and Livia Owen, "Combating new COVID-19 variants in Indonesia : Is accelerating four-dose vaccinations sufficient?", *Journal of Interdisciplinary Mathematics* 28 (2025), 2491–2517, <https://doi.org/10.47974/jim-1999>; preprint arXiv:2309.00219 (2023), <https://doi.org/10.48550/arXiv.2309.00219>. Locators and quotations are those of arXiv:2309.00219v1: Section 2 (model and parameters), Theorem 1 (boundedness and invariant region), Theorem 2 with the formula for $\mathcal R_0$ (disease-free equilibrium), Section 3.2 with Theorem 3 (endemic equilibrium).
