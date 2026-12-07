# Maximal solution without interior explosion

This page concerns the existence and uniqueness of solutions of a demographic diffusion on the open quadrant, such as the chemical Langevin predator–prey model. It asks what can end a solution that starts inside the quadrant before that solution reaches the boundary.

**Setting.** Let $D=(0,\infty)^2$ be the open quadrant of prey and predator densities $x=(N,P)$. Consider the Itô SDE $dX=b(X)\,dt+\Sigma(X)\,dW$ on $D$, where $b:D\to\mathbb R^2$ is the drift, $\Sigma$ is a $2\times r$ matrix-valued coefficient on $D$, $W$ is a standard $r$-dimensional Brownian motion, and $\Sigma\Sigma^{\mathsf T}=a$ is the covariance. In the chemical Langevin predator–prey model, $b(x)=\sum_kf_k(x)\nu_k$ and $a(x)=\frac1\Omega\sum_kf_k(x)\,\nu_k\nu_k^{\mathsf T}$, for demographic events $k$ with intensities $f_k(x)$ and stoichiometric jumps $\nu_k\in\mathbb R^2$ in a system of size $\Omega$. The generator is $LV=\nabla V\cdot b+\tfrac12\operatorname{tr}(a\nabla^2V)$ for $V\in C^2(D)$, where $\nabla V$ is the gradient, $\nabla^2V$ the Hessian and $\operatorname{tr}$ the trace. A set $K\Subset D$ is precompact in $D$: its closure is compact and lies in $D$. The time $\tau_{\partial D}=\inf\{t\ge0:X_t\notin D\}$ is the first time the solution hits the boundary $\partial D$, and the lifetime $\tau^*$ of a maximal solution is the time up to which it is defined.

**Theorem.** Assume

- (A1) on every precompact $K\Subset D$ the coefficients $b$ and $\Sigma$ are Lipschitz and bounded;
- (A2) there are $V_\infty\in C^2(D;[0,\infty))$ and $C>0$ with $LV_\infty\le C(1+V_\infty)$ on $D$ and $V_\infty(x)\to\infty$ as $\|x\|\to\infty$ in $D$.

Then from every $x_0\in D$ there is a unique maximal strong solution with lifetime $\tau^*\in(0,\infty]$, and $\mathbb P(\tau^*<\infty,\ \tau^*<\tau_{\partial D})=0$: if the lifetime is finite, the solution reaches (or approaches) $\partial D$ at $\tau^*$.

Without (A2) this fails: $dN=N^2\,dt$, $dP=0$ has locally Lipschitz coefficients but explodes at $t=1$ from $(N_0,P_0)=(1,1)$ inside $D$.

## Sources

- J. Yu, L. S. Wang, "Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework with Cross-Covariance", *PLOS One* 21(5) (2026), e0350127, Theorem 7.1, <https://doi.org/10.1371/journal.pone.0350127> (preprint arXiv:2602.22489).
