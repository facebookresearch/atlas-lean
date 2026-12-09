# Dose ordering of resistant populations

This page compares two treatments of a tumor made of treatment-sensitive and fully resistant cells. Both start from the same initial condition, and one treatment's dose never exceeds a constant that the other's dose never falls below. The question is how their resistant populations compare over time.

**Model.** A tumor consists of treatment-sensitive cells $S$ and fully resistant cells $R$, with total size $N=S+R$, under a treatment level $L(t)\in[0,L_{\max}]$ that is strongly piecewise $C^1$ (there are times $0=t_0<t_1<\dots<t_m$ such that on each $[t_k,t_{k+1})$ and on $[t_m,\infty)$, $L$ coincides with a $C^1$ function defined on a neighbourhood of that interval):

$$\frac{dN}{dt}=f_N(N,R,L),\qquad \frac{dR}{dt}=f_R(N,R),$$

where, on $R_0\le R\le N\le N_{\rm crit}$, $f_N$ is non-increasing in $L$ and positive when $L=0$ (untreated tumors grow), and $f_R$ is positive and non-increasing in $N$ (resistant cells always grow, but more slowly in larger tumors: competition); moreover $f_N$ and $f_R$ are $C^1$ on a neighbourhood of $\{R_0\le R\le N\le N_{\rm crit},\ 0\le L\le L_{\max}\}$, and $R(t)<N(t)$ for all $t$. No monotonicity of the sensitive growth rate in $R$ is assumed, so Norton–Simon chemotherapy models and mutations from sensitive to resistant cells are included. Here $L_{\max}$ is the treatment level of the maximal tolerated dose, and $N_{\rm crit}$ is the tumor size at which the patient dies.

Two treatments $L_1(t)$ and $L_2(t)$ are compared from the same initial condition $(R(0),N(0))=(R_0,N_0)$. $R_1(t)$ and $R_2(t)$ denote the resistant populations at time $t$ under them, and $\bar L$ is a constant.

**Proposition.** If $L_1(t)\le\bar L\le L_2(t)$ for all $t$, then $R_1(t)\le R_2(t)$ for all $t$; in particular a higher constant dose, or treating earlier, never reduces the resistant population.

## Expansion

Because $\dot R=f_R(N,R)>0$, the resistant count is strictly increasing and can serve as a clock. Writing $\tilde N(r)$ and $\tilde S(r)$ for tumor sizes at the moment $R=r$, a treatment with pointwise larger $\tilde N(r)$ makes resistant cells grow more slowly (competition), so it reaches every resistant level later: comparison along $r$ replaces comparison along $t$. A lower dose keeps more sensitive cells, hence a larger tumor at each resistant level, hence slower resistance; this comparison principle on the resistant-size axis is what removes the earlier assumption that sensitive growth be non-increasing in $R$.

## Sources

- Frank Alvarez, Yannick Viossat, "Tumor containment for Norton-Simon models", arXiv:2211.17041: Proposition 1. <https://doi.org/10.48550/arXiv.2211.17041> Published version: Journal of Mathematical Biology 88 (2024) 41, <https://doi.org/10.1007/s00285-024-02062-3>.
