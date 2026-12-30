# Invasion-rate criterion for stochastic coexistence

Let $n\ge1$ species and $m\ge1$ environments be given. A state is a pair $(x,k)$ of densities $x\in[0,\infty)^n$ and an environment $k\in\{1,\dots,m\}$; the interior is the set of states with $x_i>0$ for every $i$, and $\|x\|=\max_i x_i$. The coefficients are per-capita drifts $f_i(x,k)$, noise amplitudes $g_i(x,k)$, a real $n\times n$ matrix $\Gamma$ with environmental covariance $\Sigma=\Gamma^{\mathsf T}\Gamma=(\sigma_{ij})$, and switching rates $q_{kl}(x)$. For a test function $\varphi(x,k)$ the generator is

$$L\varphi(x,k)=\sum_i x_if_i(x,k)\,\partial_i\varphi(x,k)+\frac12\sum_{i,j}x_ix_jg_i(x,k)g_j(x,k)\sigma_{ij}\,\partial_i\partial_j\varphi(x,k)+\sum_l q_{kl}(x)\varphi(x,l).$$

Let $(K_t)_{t\ge0}$ be Markov kernels on the states, with $K_0$ the identity and $K_{s+t}=K_tK_s$. Let $Z$ be an adapted process on a filtered measurable space with a probability law $P_z$ for each starting state $z$. Under $P_z$, almost surely $Z_0=z$, the densities are continuous in time and the environment is right-continuous with finitely many jumps on each bounded time interval. The law of $Z_t$ is $K_t(z,\cdot)$. For each real-valued test function $\varphi$ such that every $\varphi(\cdot,k)$ is twice continuously differentiable with compact support on $\mathbb R^n$, the process $\varphi(Z_t)-\varphi(Z_0)-\int_0^tL\varphi(Z_s)\,ds$ is a martingale under $P_z$.

Assume:

- each $f_i(\cdot,k)$ and $g_i(\cdot,k)$ is locally Lipschitz;
- each $q_{kl}$ is continuous and bounded, $q_{kl}\ge0$ for $k\ne l$, $\sum_l q_{kl}(x)=0$, and at every $x$ each environment reaches every other through steps $a\to b$ with $a\ne b$ and $q_{ab}(x)>0$;
- either (piecewise deterministic case) $g\equiv0$ and there are $c_i>0$ and $R$ with $\sum_ic_ix_if_i(x,k)<0$ whenever $\|x\|\ge R$; or (dissipative case) there are $c_i>0$, $\gamma>0$, $\eta>0$ and $R$ such that, with $u=1+\sum_ic_ix_i$, whenever $\|x\|\ge R$,

    $$\frac{\sum_ic_ix_if_i}{u}-\frac{\sum_{i,j}\sigma_{ij}c_ic_jx_ix_jg_ig_j}{2u^2}+\gamma\Big(1+\sum_i\big(|f_i|+g_i^2\big)\Big)\le-\eta$$

    at $(x,k)$, and, when $m=1$, the matrix $\big(g_i g_j\sigma_{ij}\big)(x,k)$ is positive definite at every state.

A boundary law is a probability $\mu$ on the states, invariant under every $K_t$, with $\mu(\text{interior})=0$; mixtures of boundary laws are boundary laws, and no ergodicity is required. The invasion rate of species $i$ at $\mu$ is

$$\lambda_i(\mu)=\int\Big(f_i(x,k)-\frac{\sigma_{ii}\,g_i(x,k)^2}{2}\Big)\,\mu(dx,dk),$$

taken to be $0$ when the integrand is not $\mu$-integrable. Suppose every boundary law $\mu$ has some $i$ with $\lambda_i(\mu)>0$. Then:

1. for every $\varepsilon>0$ there is $\delta>0$ such that $\liminf_{t\to\infty}K_t\big((x,k),\{\text{every density}\ge\delta\}\big)\ge1-\varepsilon$ for every interior state $(x,k)$;
2. if $K$ has an accessible Doeblin point, or $m=1$ and the matrix $(g_ig_j\sigma_{ij})$ is positive definite at every state, there is exactly one invariant probability $\pi$ carried by the interior, and $K_t(z,\cdot)\to\pi$ in total variation distance for every interior state $z$;
3. if moreover $m=1$ and $(g_ig_j\sigma_{ij})$ is positive definite at every state, there is $\alpha>0$ such that for every interior state $z$ some $C>0$ gives a total variation distance from $K_t(z,\cdot)$ to $\pi$ of at most $Ce^{-\alpha t}$ for all $t\ge0$.

Here an accessible Doeblin point is an interior state $z$ such that from every interior state every open set containing $z$ has positive $K_t$-probability for some $t$, and some neighbourhood $U$ of $z$, time $t>0$ and nonzero measure $\xi$ satisfy $\xi\le K_t(y,\cdot)$ for every $y\in U$.

## Remarks

The source's claims beyond the statement above. Hening and Li also state exponential convergence in total variation for piecewise deterministic processes and switching diffusions under their respective extra irreducibility assumptions (Theorems 3.1 and 4.1). They describe a numerical approximation of the invariant law in §5 and give a conditional error bound in Appendix B.1, Theorem B.1. The cited preprint does not settle these claims.

## Sources

- Alexandru Hening and Yao Li, *Stationary distributions of persistent ecological systems*, arXiv:2003.04398v2 (2021), <https://arxiv.org/abs/2003.04398v2>: models (2.1), (3.1)–(3.2), (4.1)–(4.2), invasion rates (2.3), (3.3), (4.3), and persistence and convergence in Theorems 2.1, 3.1 and 4.1 with Appendices A.1–A.3. The martingale formulation, the restriction of the linear drift inequality to large densities and the zero value for a nonintegrable rate are conventions of this statement.
- Michel Benaïm, *Stochastic Persistence*, arXiv:1806.08450v3 (2023), <https://arxiv.org/abs/1806.08450v3>: accessibility (§4.3, p. 24) and the Doeblin condition (§4.4, (27)), used in Theorem 4.10 and in the proof of Corollary 6.3(ii)(a).
