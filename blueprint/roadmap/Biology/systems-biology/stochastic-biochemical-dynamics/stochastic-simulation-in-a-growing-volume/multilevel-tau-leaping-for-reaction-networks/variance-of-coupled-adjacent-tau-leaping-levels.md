# Variance of coupled adjacent tau-leaping levels

This page concerns two tau-leaping approximations of a scaled stochastic reaction network at successive levels of a multilevel scheme, with steps $h_\ell$ and $h_{\ell-1}$, coupled path by path. It asks how large the variance of the difference of a smooth function of the two coupled paths can be, in terms of the system size $N$ and the step $h_\ell$.

**Setting.** A stochastic reaction network with $d$ species and $K$ reactions has reaction vectors $\zeta_k$ (the change in the species counts when reaction $k$ fires) and raw intensities $\lambda_k$. It is scaled by a system-size parameter $N$. Species are normalized as $X_i^N=N^{-\alpha_i}X_i$, with $\alpha_i\ge0$ chosen so that $X_i^N=O(1)$. Reaction vectors become $\zeta_k^N$, with components $\zeta_{ki}^N=N^{-\alpha_i}\zeta_{ki}$, so that $\zeta_k^N=O(N^{-\rho_k})$ where $\rho_k=\min\{\alpha_i:\zeta_{ki}^N\ne0\}$. Raw intensities are written $\lambda_k=N^{r_k}\lambda_k^N$ with $\lambda_k^N=O(1)$. Finally $\rho=\min_k\rho_k$, $\gamma=\max_k(r_k-\rho_k)$ (the natural time scale), and $c_k=r_k-\gamma\le\rho_k$. The tau-leaping approximation with step $h>0$ is

$$Z_h^N(t)=Z_h^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N\big(Z_h^N(\lfloor s/h\rfloor h)\big)\,ds\Big)\zeta_k^N,$$

with $Y_k$ independent unit-rate Poisson processes. For a time horizon $T>0$ and a fixed positive integer refinement factor $m$, the tau-leap process at level $\ell$ is $Z^N_\ell=Z^N_{h_\ell}$ with step $h_\ell=Tm^{-\ell}$. Successive levels $(Z^N_\ell,Z^N_{\ell-1})$ are coupled by the split-Poisson construction. For each reaction $k$, a shared unit-rate Poisson process runs at the minimum of the two intensities, and independent unit-rate Poisson processes run at the excess of each intensity over that minimum. $\operatorname{Var}$ denotes variance.

**Running assumption.** Both coupled processes start from a common deterministic state $Z_\ell^N(0)=Z_{\ell-1}^N(0)=x(0)$ independent of $N$. There is $C>0$ such that $\sum_k|\lambda_k^N|$, $\sum_k|\partial_j\lambda_k^N|$ and $\sum_k|\partial_i\partial_l\lambda_k^N|$ are all bounded by $C$, for every state and all $i,j,l=1,\dots,d$.

**Theorem.** Let $f:\mathbb R^d\to\mathbb R$ be $C^2$ with first and second partial derivatives bounded by $M$. Under the running assumption and the coupling, for $0\le t\le T$, the same form of bound, with constants $\bar D_1,\bar D_2$, holds for $\operatorname{Var}\big(f(Z^N_\ell(t))-f(Z^N_{\ell-1}(t))\big)$ with $h=h_\ell$, as for coupled exact and tau-leaping paths:

$$\operatorname{Var}\big(f(Z^N_\ell(t))-f(Z^N_{\ell-1}(t))\big)\le\bar D_1(N^{\gamma}T,d,M)\,N^{-\rho}(N^{\gamma}h_\ell)^2+\bar D_2(N^{\gamma}T,d,M)\,N^{-\rho}(N^{\gamma}h_\ell),$$

where $\bar D_1,\bar D_2$ are positive constants that are functions of $N^\gamma T$, $d$ and $M$.

## Sources

- D. F. Anderson, D. J. Higham, Y. Sun, *Complexity of Multilevel Monte Carlo Tau-Leaping*, SIAM J. Numer. Anal. 52 (2014); arXiv:1310.2676. <https://doi.org/10.48550/arXiv.1310.2676> — Corollary 1.
