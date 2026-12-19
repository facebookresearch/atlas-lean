# Optimality of equal fractionated doses under Emax pharmacodynamics and the Norton–Simon hypothesis

**Setting.** Let $\xi,\theta,L_0,T,\lambda,\sigma,k_1,k_2>0$ with $L_0<\theta$, let $\tilde k_2=k_2/\sigma$, and let $0<d_{\min}<d_{\max}$ (the source's standing assumption). [Tumour volume](tumour-volume.md) $L(t)$ grows by the Gompertz law and the cytotoxic effect $\rho$ follows the Norton–Simon hypothesis (kill proportional to the untreated growth rate):

$$L'(t)=\xi L(t)\log\Big(\frac{\theta}{L(t)}\Big)\big(1-\rho(t)\big),\qquad L(0)=L_0 .$$

For a function $\rho$ write

$$L_\rho(t)=\theta\exp\Big(\log(L_0/\theta)\,\exp\Big(-\xi\int_0^t\big(1-\rho(s)\big)\,ds\Big)\Big).$$

A schedule is $N$ doses $d_i\in[d_{\min},d_{\max}]$ given at times $0\le t_1<\dots<t_N<T$; put $t_{N+1}=T$. The drug concentration follows one-compartment bolus kinetics $c'(t)=-\lambda c(t)+\sum_{i=1}^N\sigma d_i\,\delta(t-t_i)$ with $c=0$ before the first dose, read in integrated form: a *bolus solution* is a function $c$ integrable on $[0,T]$ with $c(s)=\sigma\sum_{t_i\le s}d_i-\lambda\int_0^sc$ for almost every $s\in[0,T]$. The effect is the Emax [response](../pharmacodynamic-response-models/response.md) $\rho(t)=k_1c(t)/(k_2+c(t))$. Let

$$A=\frac{\prod_{i=1}^N\big(\sum_{j<i}d_je^{\lambda(t_j-t_i)}+d_i+\tilde k_2\big)}{\prod_{i=1}^N\big(\sum_{j\le i}d_je^{\lambda(t_j-t_{i+1})}+\tilde k_2\big)},\qquad \hat f_1(N,d)=\prod_{i=1}^N\Big(1+\frac{d_i}{\tilde k_2}\Big).$$

For a real $\tilde T$, let $N_{\min}=\lceil\tilde T/\log(1+d_{\max}/\tilde k_2)\rceil$, $N_{\max}=\lceil\tilde T/\log(1+d_{\min}/\tilde k_2)\rceil$ and $d^*=\tilde k_2\big(e^{\tilde T/(N_{\max}-1)}-1\big)$, and call doses $d_1,\dots,d_N$ *feasible* when $\hat f_1(N,d)\ge e^{\tilde T}$ and every $d_i\in[d_{\min},d_{\max}]$.

**Theorem.**

1. *Tumour equation.* For $\rho\in L^\infty(0,T)$, $L_\rho$ is Lipschitz on $[0,T]$, $L_\rho(0)=L_0$, and $L_\rho$ satisfies the tumour equation at almost every $t\in(0,T)$; every Lipschitz $L$ on $[0,T]$ with $L(0)=L_0$ that satisfies it almost everywhere on $(0,T)$ equals $L_\rho$ on $[0,T]$.
2. There is a strictly decreasing function $\Phi$ with $L_\rho(T)=\Phi\big(\int_0^T\rho\big)$ for every $\rho\in L^\infty(0,T)$.
3. *Bolus kinetics.* For each schedule there is a bolus solution that satisfies the integrated equation at every $s\in[0,T]$, every bolus solution agrees with it almost everywhere on $[0,T]$, and the Emax effect $\rho$ of a bolus solution has

    $$\int_0^T\rho(s)\,ds=\frac{k_1}{\lambda}\log A .$$

4. *Fast clearance.* For fixed doses $d$ and fixed $T$, if the rate $\lambda>0$ and increasing times $t_i$ vary so that every $\lambda(t_{i+1}-t_i)\to+\infty$, then $A\to\hat f_1(N,d)$, which does not depend on the administration times.
5. *Curative problem, fixed $N$.* If $D/d_{\max}\le N\le D/d_{\min}$, the doses $d_i=D/N$ have total $D$ and lie in $[d_{\min},d_{\max}]$, and every $d$ with $\sum_id_i=D$ and $d_i\in[d_{\min},d_{\max}]$ has $\hat f_1(N,d)\le\hat f_1(N,D/N)$, with equality only for $d_i=D/N$.
6. *Curative problem over $N$.* If $[D/d_{\max},D/d_{\min}]$ contains an integer, then it contains $\hat N=\lfloor D/d_{\min}\rfloor$, and every $(N,d)$ with $\sum_id_i=D$ and $d_i\in[d_{\min},d_{\max}]$ has $\hat f_1(N,d)\le\hat f_1(\hat N,D/\hat N)$, with equality only for $N=\hat N$ and $d_i=D/\hat N$.
7. *Final-size bound.* For $0<L_*<\theta$, each schedule and each bolus solution $c$ with Emax effect $\rho$: $L_\rho(T)\le L_*$ if and only if $A\ge e^{\tilde T_R}$, where $\tilde T_R=\frac{\lambda}{k_1}(T+T_R)$ and $T_R=\frac{1}{\xi}\log\frac{\log(L_*/\theta)}{\log(L_0/\theta)}$.
8. *Palliative problem, fixed $N$.* For every real $\tilde T$ and every $N$ with $N_{\min}\le N\le N_{\max}-1$, the doses $d_i=\tilde k_2\big(e^{\tilde T/N}-1\big)$ are feasible, and every feasible $d$ has total dose at least theirs, with equality only for these doses.
9. *Palliative problem over $N$.* $\tilde T>\log(1+d_{\min}/\tilde k_2)$ if and only if $N_{\max}\ge2$. In that case, if $N_{\min}\le N_{\max}-1$ and $(N_{\max}-1)d^*\le N_{\max}d_{\min}$, then $N_{\max}-1$ doses $d^*$ are feasible and every feasible $(N,d)$ has total dose at least theirs; otherwise $N_{\max}$ doses $d_{\min}$ satisfy $\hat f_1\ge e^{\tilde T}$ and every feasible $(N,d)$ has total dose at least $N_{\max}d_{\min}$.
10. If $0<\tilde T\le\log(1+d_{\min}/\tilde k_2)$, then $N_{\max}=1$, one dose $d_{\min}$ satisfies $\hat f_1\ge e^{\tilde T}$, and every feasible $(N,d)$ has total dose at least $d_{\min}$, with equality only for one dose $d_{\min}$.
11. If $\tilde T\le0$, every $d$ with all $d_i\ge0$ has $\hat f_1(N,d)\ge e^{\tilde T}$, and $N_{\max}\le0$. If $N_{\max}\ge2$ and $N_{\max}-1<N_{\min}$, then $d^*>d_{\max}$. For example, $\tilde k_2=1$, $d_{\min}=1$, $d_{\max}=1.1$ and $\tilde T=1$ give $N_{\min}=N_{\max}=2$, $d^*=e-1>d_{\max}$ and $(N_{\max}-1)d^*<N_{\max}d_{\min}=2$, while two doses $1$ satisfy $\hat f_1\ge e$ and every feasible $(N,d)$ has total dose at least $2$.

With $\tilde T=\tilde T_R$, items 8 to 10 concern the palliative problem of minimizing the total dose subject to $L(T)\le L_*$, with $A$ in the bound of item 7 replaced by its fast-clearance limit $\hat f_1$ of item 4.

## Remarks

The source's claims beyond the statement above. The source's Corollary 2 states a global optimum assuming only "$d_{\min}>0$ and (25)", where (25) is $[N_{\min},N_{\max}]\cap\mathbb N\neq\emptyset$, with case a) "$\hat N=N_{\max}-1$ and $\hat d_i=d^*$ ... if $(N_{\max}-1)d^*\le N_{\max}d_{\min}$".

## Sources

- Luis A. Fernández, Cecilia Pola, Judith Sáinz-Pardo, "A mathematical justification for metronomic chemotherapy in oncology", Mathematical Modelling of Natural Phenomena 17 (2022), 12, <https://doi.org/10.1051/mmnp/2022010>. Published version of arXiv:2110.07250, cited next; locators there refer to the arXiv version.
- Luis A. Fernández, Cecilia Pola, Judith Sáinz-Pardo, "A mathematical justification for metronomic chemotherapy in oncology", arXiv:2110.07250 (2021): Theorem 1, Proposition 1, Lemma 1, problems $(\hat P_1)$ and $(\hat P_2)$, Theorems 2–3 and Corollaries 1–2. Item 9 adds $N_{\max}\ge2$ and, in case a), $N_{\min}\le N_{\max}-1$ to the source's Corollary 2, and item 11, derived here, states the cases they exclude. <https://doi.org/10.48550/arXiv.2110.07250>
