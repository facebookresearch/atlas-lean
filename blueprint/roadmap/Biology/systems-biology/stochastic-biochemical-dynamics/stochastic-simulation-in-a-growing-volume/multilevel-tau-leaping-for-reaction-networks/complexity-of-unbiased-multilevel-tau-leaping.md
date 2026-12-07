# Complexity of unbiased multilevel tau-leaping

This page concerns the unbiased variant of multilevel Monte Carlo tau-leaping for an expected value $\mathbb E f(X^N(T))$ of a scaled stochastic reaction network, which corrects the finest tau-leaping level with exact paths. It asks for an upper bound on its computational cost in terms of the accuracy $\epsilon$, the system size $N$ and the cost of one exact path.

**Setting.** A stochastic reaction network with $d$ species and $K$ reactions has reaction vectors $\zeta_k$ (the change in the species counts when reaction $k$ fires) and raw intensities $\lambda_k$. It is scaled by a system-size parameter $N$. Species are normalized as $X_i^N=N^{-\alpha_i}X_i$, with $\alpha_i\ge0$ chosen so that $X_i^N=O(1)$. Reaction vectors become $\zeta_k^N$, with components $\zeta_{ki}^N=N^{-\alpha_i}\zeta_{ki}$, so that $\zeta_k^N=O(N^{-\rho_k})$ where $\rho_k=\min\{\alpha_i:\zeta_{ki}^N\ne0\}$. Raw intensities are written $\lambda_k=N^{r_k}\lambda_k^N$ with $\lambda_k^N=O(1)$. Finally $\rho=\min_k\rho_k$, $\gamma=\max_k(r_k-\rho_k)$ (the natural time scale), and $c_k=r_k-\gamma\le\rho_k$. The exact process and the tau-leaping approximation with step $h>0$ are

$$X^N(t)=X^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N(X^N(s))\,ds\Big)\zeta_k^N,$$

$$Z_h^N(t)=Z_h^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N\big(Z_h^N(\lfloor s/h\rfloor h)\big)\,ds\Big)\zeta_k^N,$$

with $Y_k$ independent unit-rate Poisson processes. The quantity $\bar N=N^{\gamma}\sum_kN^{c_k}$ is the order of magnitude of the cost of one exact path. For a time horizon $T>0$, a fixed positive integer $M$ and levels $\ell=\ell_0,\dots,L$, the tau-leap process at level $\ell$ is $Z^N_\ell=Z^N_{h_\ell}$ with step $h_\ell=TM^{-\ell}$. The pairs $(Z^N_\ell,Z^N_{\ell-1})$ and $(X^N,Z^N_L)$ are coupled by the split-Poisson construction: a shared process runs at the minimum of the two intensities and independent processes run at the excesses. All processes start from a common deterministic state $x(0)$ independent of $N$. There is $C>0$ such that $\sum_k|\lambda_k^N|$, $\sum_k|\partial_j\lambda_k^N|$ and $\sum_k|\partial_i\partial_l\lambda_k^N|$ are all bounded by $C$. The function $f:\mathbb R^d\to\mathbb R$ is $C^2$ with bounded first and second partial derivatives.

The biased estimator is $Q_B=\sum_{\ell=\ell_0}^LQ_\ell$, with $Q_{\ell_0}=\frac1{n_0}\sum_{i=1}^{n_0}f(Z^N_{\ell_0,[i]}(T))$ and $Q_\ell=\frac1{n_\ell}\sum_{i=1}^{n_\ell}\big(f(Z^N_{\ell,[i]}(T))-f(Z^N_{\ell-1,[i]}(T))\big)$ for $\ell>\ell_0$, from independent coupled samples. The unbiased variant is $Q_B+Q_E$, where the exact-versus-finest-level correction is $Q_E=\frac1{n_E}\sum_{i=1}^{n_E}\big(f(X^N_{[i]}(T))-f(Z^N_{L,[i]}(T))\big)$ from $n_E$ independent coupled pairs. The constants $\bar C_1,\bar C_2$ are those of the bound $\operatorname{Var}\big(f(X^N(t))-f(Z_h^N(t))\big)\le\bar C_1N^{-\rho}(N^\gamma h)^2+\bar C_2N^{-\rho}N^\gamma h$ in [Variance of coupled exact and tau-leaping paths](variance-of-coupled-exact-and-tau-leaping-paths.md). The cost counts the simulation steps, so one coupled tau-leap pair at level $\ell$ costs of order $h_\ell^{-1}$ and one coupled exact-versus-finest pair costs of order $\bar N$. $\epsilon>0$ is the target root-mean-square error.

**Proposition.** Suppose $\gamma\le0$, $\bar C_1$ is not much larger than $\bar C_2$, the coarsest level is $\ell_0=0$, $h_L=O(\epsilon)$ (so there are $L=O(|\ln\epsilon|)$ levels), and $h_L^{-1}$ is at most a fixed constant multiple of $\bar N$. Take, to order of magnitude, $n_0=N^{-\rho}N^{\gamma}(L+2)\epsilon^{-2}$, $n_\ell=N^{-\rho}N^{\gamma}(L+2)h_\ell\epsilon^{-2}$ and $n_E=N^{-\rho}N^{\gamma}(L+2)h_L\epsilon^{-2}$ samples. Then the unbiased variant, which adds a coupled exact-versus-finest-level correction, reaches root-mean-square error $\epsilon$ at a computational cost bounded above, in order of magnitude, by

$$N^{-\rho}N^{\gamma}\epsilon^{-2}(\ln\epsilon)^2+\max\{N^{-\rho}N^{\gamma}|\ln\epsilon|\,h_L\epsilon^{-2},1\}\cdot\bar N.$$

## Expansion

Earlier analysis bounded the variance by the $L^2$ distance between coupled paths, giving $\bar C_{11}(N^\gamma h)^2+\bar C_{22}N^{-\rho}N^\gamma h$. The $h^2$ term, not multiplied by $N^{-\rho}$, usually dominated, and it added a term of order $\max\{N^{2\gamma}h_L^2\epsilon^{-2},1\}\cdot\bar N$ to the complexity. The direct variance bound removes that term.

## Sources

- D. F. Anderson, D. J. Higham, Y. Sun, *Complexity of Multilevel Monte Carlo Tau-Leaping*, SIAM J. Numer. Anal. 52 (2014); arXiv:1310.2676. <https://doi.org/10.48550/arXiv.1310.2676> — section on consequences for complexity.
