# Global weak error of the weak trapezoidal method

This page asks how large the weak error (bias) of the weak trapezoidal tau-leaping method is over a time horizon $T$, for a scaled stochastic reaction network. The error is measured in operator norms that track both the step size $h$ and the natural scalings of the system in a large parameter $N$.

**Setting.** A stochastic reaction network (or other population process) with reactions $k=1,\dots,R$, propensities $\lambda_k$ and reaction vectors $\zeta_k$ is written, after normalizing abundances by powers of a large parameter $N$, in the scaled random-time-change form

$$X^N(t)=X^N(0)+\sum_{k=1}^RY_k\Big(N^\gamma\int_0^tN^{c_k}\lambda_k(X^N(s))\,ds\Big)\zeta^N_k,$$

with $Y_k$ independent unit Poisson processes, $\gamma$ and $c_k$ real exponents such that $|\zeta^N_k|=O(N^{-c_k})$, $|\zeta^N_k|=N^{-m_k}$ (so $c_k\le m_k$), and $X^N$, $\lambda_k$ of order one. The scaled intensities $\lambda_k$ and all their derivatives are uniformly bounded. $\gamma$ is the natural time scale. In these coordinates reaction $k$ fires at intensity $\lambda'_k(x) = N^{\gamma+c_k}\lambda_k(x)$ and moves the state by $\zeta^N_k$ (write $\zeta_k = \zeta^N_k$). The **weak trapezoidal method** with step $h$ fixes $\theta\in(0,1)$ and sets $\alpha_1=\frac1{2\theta(1-\theta)}$, $\alpha_2=\frac{(1-\theta)^2+\theta^2}{2\theta(1-\theta)}$. From the state $Z$ at the start of the step, it takes a Poisson leap of length $\theta h$ to a $\theta$-midpoint $y^*=Z+\sum_k\mathrm{Poisson}(\lambda'_k(Z)\theta h)\zeta_k$, followed by a leap with intensities $[\alpha_1\lambda'_k(y^*)-\alpha_2\lambda'_k(Z)]^+(1-\theta)h$, where $[a]^+=\max\{a,0\}$. Error is measured with the scaled difference operators $\nabla^N_kf(x)=N^{c_k}(f(x+\zeta^N_k)-f(x))$: for a function $f$ (scalar or vector valued, with the sup norm over components), $\|f\|^{\nabla^N}_n = \sup_{|I|\le n}\|\nabla^N_I f\|_\infty$, the supremum over multisets $I = \{\ell_1, \dots, \ell_{|I|}\}$ of $\{1,\dots,R\}$ with $\nabla^N_I = \nabla^N_{\ell_1}\cdots\nabla^N_{\ell_{|I|}}$ (so $\|f\|^{\nabla^N}_0 = \|f\|_\infty$); for an operator $Q$ on functions, $\|Q\|^{\nabla^N}_{j\to\ell} = \sup_{f\ne0}\|Qf\|^{\nabla^N}_\ell/\|f\|^{\nabla^N}_j$; and $\|\lambda\|^{\nabla^N}_j$ is $\|\cdot\|^{\nabla^N}_j$ of the vector $\lambda = (\lambda_1, \dots, \lambda_R)$. The exact semigroup is $\mathcal P_tf(x)=\mathbb E_xf(X^N(t))$. The one-step operator is $P_{\mathcal T,h}f(x)=\mathbb E_xf(Z^N_{\mathcal T}(h))$, where $Z^N_{\mathcal T}$ is the weak trapezoidal approximation started at $x$, and $P^n_{\mathcal T,h}$ is its $n$-th power. The constant is $C_3=2\big(3R\,\|\lambda\|^{\nabla^N}_1+2R\,\|\lambda\|^{\nabla^N}_3\big)$.

**Theorem.** Let $h<N^{-\gamma}$, $T=nh$, $P_{\mathcal T,h}$ the one-step operator of the weak trapezoidal method and $\mathcal P_t$ the exact semigroup. Assume that $\alpha_1\lambda_k(x+\zeta^N_j)-\alpha_2\lambda_k(x)\ge0$ for all states $x$ and all $k,j$. Then

$$\|P^n_{\mathcal T,h}-\mathcal P_{nh}\|^{\nabla^N}_{3\to0}=O\big(N^{3\gamma}h^2\,e^{C_3N^\gamma T}\big),$$

with $C_3=O(\|\lambda\|^{\nabla^N}_3)$ explicit. So, under that condition, the weak trapezoidal method is second order in $h$ regardless of how $h$ compares with $N$.

## Expansion

A Lax-equivalence-type estimate bounds the global error by $n$ times the local (one-step) error times the growth of the exact semigroup in the $\nabla^N$-norms: $\|P^n_{\mathcal T,h}-\mathcal P_{nh}\|_{3\to0}=O\big(n\|P_{\mathcal T,h}-\mathcal P_h\|_{3\to0}\max_\ell\|\mathcal P_{\ell h}\|_{3\to3}\big)$, and $\|\mathcal P_tf\|^{\nabla^N}_3\le\|f\|^{\nabla^N}_3e^{N^\gamma C_3t}$. The local error is $O(N^{3\gamma}h^3)$ for the weak trapezoidal method, whose two Poisson stages are weighted by $\alpha_1,\alpha_2$ (with $\alpha_1-\alpha_2=1$) so that the second-order terms of the local expansion cancel. The bound grows like $e^{N^\gamma T}$, so it is informative when $\gamma\le0$.

## Sources

- David F. Anderson and Masanori Koyama, "Weak Error Analysis of Numerical Methods for Stochastic Models of Population Processes", Multiscale Modeling & Simulation 10 (2012), 1493–1524, <https://doi.org/10.1137/110849699>; numbering as in arXiv:1102.2922: Theorem 6.7.
