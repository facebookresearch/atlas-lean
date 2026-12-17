# Generator expansion for the scaled two-environment model

For the scaled two-environment jump process with parameters $\bar u,s,\alpha$, let $L_n$ be the infinitesimal generator of the joint frequency and sign process. Thus $L_nF(p,z)$ is the right derivative at $t=0$ of the expectation of $F(P_t^{(n)},Z_t^{(n)})$ started from $(p,z)$. On real-valued functions $F$ on $[0,1]\times\{-1,1\}$ with $C^3$ frequency sections, define

$$\begin{aligned} NF(p,z)&=\tfrac12\bar u^2 p(1-p)\partial_p^2 F(p,z),\\ SF(p,z)&=-z\bar u s p(1-p)\partial_p F(p,z),\\ EF(p,z)&=\tfrac12\bigl(F(p,-1)+F(p,1)\bigr)-F(p,z). \end{aligned}$$

Here a $C^k$ section has continuous derivatives through order $k$ on the closed interval, with one-sided derivatives at the endpoints. For every such $F$ there is a finite constant $C_F$, independent of $n,p,z$, such that for all integers $n\ge 1$,

$$\sup_{p\in[0,1],\,z\in\{-1,1\}}\left|L_nF(p,z)-NF(p,z)-n^{\alpha}SF(p,z)-n^{2\alpha}EF(p,z)\right|\le C_F n^{-1/2+2\alpha}.$$

## Depends on

- [Scaled two-environment allele-frequency jump model](scaled-two-environment-jump-model.md)

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge, and A. Klimek, "The spatial Lambda-Fleming-Viot process with fluctuating selection", Electronic Journal of Probability 26 (2021), article 25, doi:10.1214/21-EJP593, Section 3.2, equations (3.1)–(3.3), p. 8, with the refresh rate in Proposition 3.4, p. 9.
