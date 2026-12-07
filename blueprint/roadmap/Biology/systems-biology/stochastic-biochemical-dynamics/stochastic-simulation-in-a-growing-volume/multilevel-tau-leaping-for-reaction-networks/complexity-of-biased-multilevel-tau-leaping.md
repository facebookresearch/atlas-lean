# Complexity of biased multilevel tau-leaping

This page concerns the biased multilevel Monte Carlo tau-leaping estimator of an expected value $\mathbb E f(X^N(T))$ for a scaled stochastic reaction network. It asks how the computational cost needed to reach a prescribed root-mean-square error $\epsilon$ grows with $\epsilon$ and with the system size $N$.

**Setting.** A stochastic reaction network with $d$ species and $K$ reactions has reaction vectors $\zeta_k$ (the change in the species counts when reaction $k$ fires) and raw intensities $\lambda_k$. It is scaled by a system-size parameter $N$. Species are normalized as $X_i^N=N^{-\alpha_i}X_i$, with $\alpha_i\ge0$ chosen so that $X_i^N=O(1)$. Reaction vectors become $\zeta_k^N$, with components $\zeta_{ki}^N=N^{-\alpha_i}\zeta_{ki}$, so that $\zeta_k^N=O(N^{-\rho_k})$ where $\rho_k=\min\{\alpha_i:\zeta_{ki}^N\ne0\}$. Raw intensities are written $\lambda_k=N^{r_k}\lambda_k^N$ with $\lambda_k^N=O(1)$. Finally $\rho=\min_k\rho_k$, $\gamma=\max_k(r_k-\rho_k)$ (the natural time scale), and $c_k=r_k-\gamma\le\rho_k$. The exact process and the tau-leaping approximation with step $h>0$ are

$$X^N(t)=X^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N(X^N(s))\,ds\Big)\zeta_k^N,$$

$$Z_h^N(t)=Z_h^N(0)+\sum_kY_k\Big(N^{\gamma}\!\int_0^tN^{c_k}\lambda_k^N\big(Z_h^N(\lfloor s/h\rfloor h)\big)\,ds\Big)\zeta_k^N,$$

with $Y_k$ independent unit-rate Poisson processes. For a time horizon $T>0$, a fixed positive integer $M$ and levels $\ell=\ell_0,\dots,L$, the tau-leap process at level $\ell$ is $Z^N_\ell=Z^N_{h_\ell}$ with step $h_\ell=TM^{-\ell}$. Successive levels $(Z^N_\ell,Z^N_{\ell-1})$ are coupled by the split-Poisson construction: a shared process runs at the minimum of the two intensities and independent processes run at the excesses. All processes start from a common deterministic state $x(0)$ independent of $N$. There is $C>0$ such that $\sum_k|\lambda_k^N|$, $\sum_k|\partial_j\lambda_k^N|$ and $\sum_k|\partial_i\partial_l\lambda_k^N|$ are all bounded by $C$. The function $f:\mathbb R^d\to\mathbb R$ is $C^2$ with bounded first and second partial derivatives.

The biased multilevel tau-leaping estimator of $\mathbb E f(X^N(T))$ is $Q_B=\sum_{\ell=\ell_0}^LQ_\ell$, with $Q_{\ell_0}=\frac1{n_0}\sum_{i=1}^{n_0}f(Z^N_{\ell_0,[i]}(T))$ and $Q_\ell=\frac1{n_\ell}\sum_{i=1}^{n_\ell}\big(f(Z^N_{\ell,[i]}(T))-f(Z^N_{\ell-1,[i]}(T))\big)$ for $\ell>\ell_0$. Here all samples are independent, each pair $(Z^N_{\ell,[i]},Z^N_{\ell-1,[i]})$ is coupled as above, and $n_\ell$ is the number of samples at level $\ell$. The level variances are the variances of the summands $f(Z^N_\ell(T))-f(Z^N_{\ell-1}(T))$. The constants $\bar C_1,\bar C_2$ are those of the bound $\operatorname{Var}\big(f(X^N(t))-f(Z_h^N(t))\big)\le\bar C_1N^{-\rho}(N^\gamma h)^2+\bar C_2N^{-\rho}N^\gamma h$ in [Variance of coupled exact and tau-leaping paths](variance-of-coupled-exact-and-tau-leaping-paths.md). The cost counts the simulation steps, so one coupled pair at level $\ell$ costs of order $h_\ell^{-1}$. $\epsilon>0$ is the target root-mean-square error.

**Proposition.** If $\gamma\le0$ and $\bar C_1$ is not much larger than $\bar C_2$, level variances are of order $N^{-\rho}N^{\gamma}h_\ell$. Choosing $n_\ell\propto N^{-\rho}N^{\gamma}(L+1)h_\ell\epsilon^{-2}$ samples per level, coarsest level $\ell_0=0$ and $h_L=O(\epsilon)$ ($L=O(|\ln\epsilon|)$ levels), the biased multilevel tau-leaping estimator of $\mathbb E f(X^N(T))$ reaches root-mean-square error $\epsilon$ at cost of order

$$N^{-\rho}N^{\gamma}\,\epsilon^{-2}\,(\ln\epsilon)^2 .$$

## Expansion

The level-wise variance budget reduces to the standard multilevel Monte Carlo cost calculation, and with variances proportional to $h_\ell$ the optimal coarsest level is $\ell_0=0$.

## Sources

- D. F. Anderson, D. J. Higham, Y. Sun, *Complexity of Multilevel Monte Carlo Tau-Leaping*, SIAM J. Numer. Anal. 52 (2014); arXiv:1310.2676. <https://doi.org/10.48550/arXiv.1310.2676> — section on consequences for complexity.
