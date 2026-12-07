# Variance of coupled exact and tau-leaping paths

This page concerns a scaled stochastic reaction network that is simulated both exactly and by tau-leaping with step $h$, with the two paths coupled. It asks how large the variance of the difference of a smooth function of the two coupled paths can be, in terms of the system size $N$ and the step $h$.

**Setting.** A stochastic reaction network with $d$ species and $K$ reactions has reaction vectors $\zeta_k$ (the change in the species counts when reaction $k$ fires) and raw intensities $\lambda_k$. It is scaled by a system-size parameter $N$. Species are normalized as $X_i^N=N^{-\alpha_i}X_i$, with $\alpha_i\ge0$ chosen so that $X_i^N=O(1)$. Reaction vectors become $\zeta_k^N$, with components $\zeta_{ki}^N=N^{-\alpha_i}\zeta_{ki}$, so that $\zeta_k^N=O(N^{-\rho_k})$ where $\rho_k=\min\{\alpha_i:\zeta_{ki}^N\ne0\}$. Raw intensities are written $\lambda_k=N^{r_k}\lambda_k^N$ with $\lambda_k^N=O(1)$. Finally $\rho=\min_k\rho_k$, $\gamma=\max_k(r_k-\rho_k)$ (the natural time scale), and $c_k=r_k-\gamma\le\rho_k$. The exact process and the tau-leaping approximation with step $h>0$ are

$$X^N(t)=X^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N(X^N(s))\,ds\Big)\zeta_k^N,$$

$$Z_h^N(t)=Z_h^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N\big(Z_h^N(\lfloor s/h\rfloor h)\big)\,ds\Big)\zeta_k^N,$$

with $Y_k$ independent unit-rate Poisson processes. The classical scaling is $c_k=\rho_k=1$, $\gamma=0$. The pair $(X^N,Z_h^N)$ is coupled by the split-Poisson construction. For each reaction $k$, a shared unit-rate Poisson process runs at the minimum of the two intensities, and independent unit-rate Poisson processes run at the excess of each intensity over that minimum. $T>0$ is the time horizon and $\operatorname{Var}$ denotes variance.

**Running assumption.** Both coupled processes start from a common deterministic state $X^N(0)=Z_h^N(0)=x(0)$ independent of $N$. There is $C>0$ such that $\sum_k|\lambda_k^N|$, $\sum_k|\partial_j\lambda_k^N|$ and $\sum_k|\partial_i\partial_l\lambda_k^N|$ are all bounded by $C$, for every state and all $i,j,l=1,\dots,d$.

**Theorem.** Let $f:\mathbb R^d\to\mathbb R$ be $C^2$ with first and second partial derivatives bounded by $M$. Under the running assumption and the coupling, for $0\le t\le T$,

$$\operatorname{Var}\big(f(X^N(t))-f(Z_h^N(t))\big)\le\bar C_1(N^{\gamma}T,d,M)\,N^{-\rho}(N^{\gamma}h)^2+\bar C_2(N^{\gamma}T,d,M)\,N^{-\rho}(N^{\gamma}h),$$

where $\bar C_1,\bar C_2$ are positive constants that are functions of $N^\gamma T$, $d$ and $M$ (and of the model constants $C$ and $K$). The constants depend on $N$ and $T$ only through $N^\gamma T$, so for fixed $T$ and $\gamma\le0$ they are bounded uniformly in $N$.

## Expansion

Earlier analysis bounded the variance by the $L^2$ distance between coupled paths. That gave $\bar C_{11}(N^\gamma h)^2+\bar C_{22}N^{-\rho}N^\gamma h$, and the $h^2$ term, not multiplied by $N^{-\rho}$, usually dominated (for instance under the classical scaling with $h>N^{-1}$). The new bound works with the variance directly. Write $f(X^N)-f(Z^N_h)$ via the centered Poisson martingales and the drift $F^N=\sum_kN^{\gamma+c_k}\lambda_k^N\zeta_k^N$, compare both processes with the deterministic ODE $\dot x^N=F^N(x^N)$, and use that every fluctuation term carries a factor $N^{-\rho}$ from the jump size. Second-order Taylor control of $f$ and Gronwall bounds with Lipschitz constant $\sqrt d\,CN^\gamma$ give constants that depend on $N^\gamma T$.

## Sources

- D. F. Anderson, D. J. Higham, Y. Sun, *Complexity of Multilevel Monte Carlo Tau-Leaping*, SIAM J. Numer. Anal. 52 (2014); arXiv:1310.2676. <https://doi.org/10.48550/arXiv.1310.2676> — Theorem 1.
