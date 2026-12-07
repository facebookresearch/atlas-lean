# Positivity invariance under a boundary barrier

This page asks when a demographic diffusion on the open quadrant, such as the chemical Langevin predator–prey model, avoids the boundary, where a species is extinct. It studies this question with a second Lyapunov function that grows near the boundary.

**Setting.** Let $D=(0,\infty)^2$ be the open quadrant of prey and predator densities $x=(N,P)$, with boundary $\partial D$. Consider the Itô SDE $dX=b(X)\,dt+\Sigma(X)\,dW$ on $D$, where $b:D\to\mathbb R^2$ is the drift, $\Sigma$ is a $2\times r$ matrix-valued coefficient on $D$, $W$ is a standard $r$-dimensional Brownian motion, and $\Sigma\Sigma^{\mathsf T}=a$ is the covariance. In the chemical Langevin predator–prey model, $b(x)=\sum_kf_k(x)\nu_k$ and $a(x)=\frac1\Omega\sum_kf_k(x)\,\nu_k\nu_k^{\mathsf T}$, for demographic events $k$ with intensities $f_k(x)$ and stoichiometric jumps $\nu_k\in\mathbb R^2$ in a system of size $\Omega$. The generator is $LV=\nabla V\cdot b+\tfrac12\operatorname{tr}(a\nabla^2V)$ for $V\in C^2(D)$, where $\nabla V$ is the gradient, $\nabla^2V$ the Hessian and $\operatorname{tr}$ the trace. A set $K\Subset D$ is precompact in $D$: its closure is compact and lies in $D$. The hypotheses are

- (A1) on every precompact $K\Subset D$ the coefficients $b$ and $\Sigma$ are Lipschitz and bounded;
- (A2) there are $V_\infty\in C^2(D;[0,\infty))$ and $C>0$ with $LV_\infty\le C(1+V_\infty)$ on $D$ and $V_\infty(x)\to\infty$ as $\|x\|\to\infty$ in $D$.

Under them, from every $x_0\in D$ there is a unique maximal strong solution, and $\tau_{\partial D}=\inf\{t\ge0:X_t\notin D\}$ is the first time it hits $\partial D$. An exhaustion of $D$ by compacts is a sequence of compact sets $K_1\subset K_2\subset\cdots\subset D$, each inside the interior of the next, whose union is $D$.

**Proposition.** Assume (A1) and (A2). If moreover there is $V_b\in C^2(D;[0,\infty))$ with

- (B1) $V_b(x)\to\infty$ as $x\to\partial D$ within $D$, and
- (B2) $LV_b\le C_b(1+V_b)$ on every set $K_n$ of an exhaustion of $D$ by compacts, with one constant $C_b>0$ for all $n$,

then $\mathbb P(\tau_{\partial D}<\infty)=0$, so the solution is global and stays in $D$ for all time.

## Sources

- J. Yu, L. S. Wang, "Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework with Cross-Covariance", *PLOS One* 21(5) (2026), e0350127, Proposition 7.2, <https://doi.org/10.1371/journal.pone.0350127> (preprint arXiv:2602.22489).
