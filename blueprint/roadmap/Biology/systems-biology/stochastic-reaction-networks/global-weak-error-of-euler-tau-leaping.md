# Global weak error of Euler tau-leaping

This page asks how large the weak error (bias) of explicit Euler tau-leaping is over a time horizon $T$, for a scaled stochastic reaction network. The error is measured in operator norms that track both the step size $h$ and the natural scalings of the system in a large parameter $N$.

**Setting.** A stochastic reaction network (or other population process) with reactions $k=1,\dots,R$, propensities $\lambda_k$ and reaction vectors $\zeta_k$ is written, after normalizing abundances by powers of a large parameter $N$, in the scaled random-time-change form

$$X^N(t)=X^N(0)+\sum_{k=1}^RY_k\Big(N^\gamma\int_0^tN^{c_k}\lambda_k(X^N(s))\,ds\Big)\zeta^N_k,$$

with $Y_k$ independent unit Poisson processes, $\gamma$ and $c_k$ real exponents such that $|\zeta^N_k|=O(N^{-c_k})$, $|\zeta^N_k|=N^{-m_k}$ (so $c_k\le m_k$), and $X^N$, $\lambda_k$ of order one. The scaled intensities $\lambda_k$ and all their derivatives are uniformly bounded. $\gamma$ is the natural time scale. In these coordinates reaction $k$ fires at intensity $\lambda'_k(x) = N^{\gamma+c_k}\lambda_k(x)$ and moves the state by $\zeta^N_k$ (write $\zeta_k = \zeta^N_k$). **Euler tau-leaping** with step $h$ fires $\mathrm{Poisson}(\lambda'_k(Z)h)$ reactions of each type $k$, with propensities frozen at the state $Z$ at the start of the step. Error is measured with the scaled difference operators $\nabla^N_kf(x)=N^{c_k}(f(x+\zeta^N_k)-f(x))$: for a function $f$ (scalar or vector valued, with the sup norm over components), $\|f\|^{\nabla^N}_n = \sup_{|I|\le n}\|\nabla^N_I f\|_\infty$, the supremum over multisets $I = \{\ell_1, \dots, \ell_{|I|}\}$ of $\{1,\dots,R\}$ with $\nabla^N_I = \nabla^N_{\ell_1}\cdots\nabla^N_{\ell_{|I|}}$ (so $\|f\|^{\nabla^N}_0 = \|f\|_\infty$); for an operator $Q$ on functions, $\|Q\|^{\nabla^N}_{j\to\ell} = \sup_{f\ne0}\|Qf\|^{\nabla^N}_\ell/\|f\|^{\nabla^N}_j$; and $\|\lambda\|^{\nabla^N}_j$ is $\|\cdot\|^{\nabla^N}_j$ of the vector $\lambda = (\lambda_1, \dots, \lambda_R)$. The exact semigroup is $\mathcal P_tf(x)=\mathbb E_xf(X^N(t))$. The one-step operator is $P_{E,h}f(x)=\mathbb E_xf(Z^N_E(h))$, where $Z^N_E$ is the Euler approximation started at $x$, and $P^n_{E,h}$ is its $n$-th power. The constant is $C_2=2\big(2R\,\|\lambda\|^{\nabla^N}_1+R\,\|\lambda\|^{\nabla^N}_2\big)$.

**Theorem.** Let $h<N^{-\gamma}$, $T=nh$, $P_{E,h}$ the one-step operator of Euler tau-leaping and $\mathcal P_t$ the exact semigroup. Then

$$\|P^n_{E,h}-\mathcal P_{nh}\|^{\nabla^N}_{2\to0}=O\big(N^{2\gamma}h\,e^{C_2N^\gamma T}\big),$$

with $C_2=O(\|\lambda\|^{\nabla^N}_2)$ explicit. So Euler tau-leaping is first order.

## Expansion

A Lax-equivalence-type estimate bounds the global error by $n$ times the local (one-step) error times the growth of the exact semigroup in the $\nabla^N$-norms: $\|P^n_{E,h}-\mathcal P_{nh}\|_{2\to0}=O\big(n\|P_{E,h}-\mathcal P_h\|_{2\to0}\max_\ell\|\mathcal P_{\ell h}\|_{2\to2}\big)$, and $\|\mathcal P_tf\|^{\nabla^N}_2\le\|f\|^{\nabla^N}_2e^{N^\gamma C_2t}$. The local error of Euler tau-leaping is $O(N^{2\gamma}h^2)$. The bound grows like $e^{N^\gamma T}$, so it is informative when $\gamma\le0$.

## Sources

- David F. Anderson and Masanori Koyama, "Weak Error Analysis of Numerical Methods for Stochastic Models of Population Processes", Multiscale Modeling & Simulation 10 (2012), 1493–1524, <https://doi.org/10.1137/110849699>; numbering as in arXiv:1102.2922: Theorem 6.4.
