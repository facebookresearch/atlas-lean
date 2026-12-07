# Unique endemic equilibrium of an SISI model

This page concerns equilibria with infection present in an SISI epidemic model with vaccination of recruits and reinfection of a partially protected class. It asks when such an endemic equilibrium exists, how many there are, and how its coordinates depend on the total infected level.

**Model.** Susceptibles $S$ become primary infections $I_1$. Recovery, or vaccination of a fraction $\upsilon\in[0,1]$ of recruits, moves individuals to a partially protected class $S_1$, which can be reinfected into $I_2$ at a reduced rate factor $\delta\in[0,1]$. Both infected classes transmit equally:

$$\begin{aligned}
\dot S&=(1-\upsilon)\Lambda-\mu S-\beta S(I_1+I_2),\\
\dot I_1&=\beta S(I_1+I_2)-(\mu+\mu'+\alpha)I_1,\\
\dot S_1&=\upsilon\Lambda+\alpha(I_1+I_2)-\mu S_1-\delta\beta S_1(I_1+I_2),\\
\dot I_2&=\delta\beta S_1(I_1+I_2)-(\mu+\mu'+\alpha)I_2,
\end{aligned}$$

with recruitment $\Lambda>0$, natural mortality $\mu>0$, disease mortality $\mu'>0$, recovery rate $\alpha>0$ and transmission rate $\beta>0$. The source writes $\upsilon$ as $v$. The basic reproduction number is

$$\mathcal R_0=\frac{\Lambda\beta\,(\delta\upsilon+1-\upsilon)}{\mu(\mu+\mu'+\alpha)} .$$

**Theorem.** There is an endemic equilibrium, one whose total infected level $I^{(1)}=I_1^{(1)}+I_2^{(1)}$ is positive, if and only if $\mathcal R_0>1$, and it is then unique: $e^{(1)}=(S^{(1)},I_1^{(1)},S_1^{(1)},I_2^{(1)})$, given explicitly in terms of $I^{(1)}$ by

$$S^{(1)}=\frac{(1-\upsilon)\Lambda}{\mu+\beta I^{(1)}},\qquad I_1^{(1)}=\frac{\beta\Lambda(1-\upsilon)I^{(1)}}{\big(\mu+\beta I^{(1)}\big)(\mu+\mu'+\alpha)},\qquad S_1^{(1)}=\frac{\upsilon\Lambda+\alpha I^{(1)}}{\mu+\delta\beta I^{(1)}},\qquad I_2^{(1)}=\frac{\delta\beta\big(\upsilon\Lambda+\alpha I^{(1)}\big)I^{(1)}}{\big(\mu+\delta\beta I^{(1)}\big)(\mu+\mu'+\alpha)}.$$

## Remarks

The source states Theorem 3 as "The model (2) has a unique positive endemic equilibrium $\mathbf e^{(1)} = (S^{(1)}, I_1^{(1)}, S_1^{(1)}, I_2^{(1)})$, where …, and $I^{(1)} = I_1^{(1)} + I_2^{(1)} > 0$, if and only if $\mathcal R_0 > 1$", and before it, for $\mathcal R_0 = 1$, concludes from "$I = 0$ or $I = -\mathcal B/\mathcal A < 0$" that "no positive endemic equilibria exist" (Section 3.2).

## Expansion

Derived here, not stated in the source: the entries of $e^{(1)}$ need not all be positive. With $\Lambda=\mu=\mu'=\alpha=1$ and $\beta=10$, $\mathcal R_0=\frac{10}{3}(\delta\upsilon+1-\upsilon)$; for $\delta=\upsilon=0$ the endemic equilibrium is $\big(\frac{3}{10},\frac{7}{30},\frac{7}{30},0\big)$, and for $\delta=\upsilon=1$ it is $\big(0,0,\frac{3}{10},\frac{7}{20}\big)$, both with $\mathcal R_0=\frac{10}{3}$. In general $S^{(1)}=I_1^{(1)}=0$ when $\upsilon=1$, and $I_2^{(1)}=0$ when $\delta=0$.

## Sources

- Benny Yong, Jonathan Hoseana and Livia Owen, "Combating new COVID-19 variants in Indonesia : Is accelerating four-dose vaccinations sufficient?", *Journal of Interdisciplinary Mathematics* 28 (2025), 2491–2517, <https://doi.org/10.47974/jim-1999>; preprint arXiv:2309.00219 (2023), <https://doi.org/10.48550/arXiv.2309.00219>. Locators and quotations are those of arXiv:2309.00219v1: Theorem 3, Section 3.2.
