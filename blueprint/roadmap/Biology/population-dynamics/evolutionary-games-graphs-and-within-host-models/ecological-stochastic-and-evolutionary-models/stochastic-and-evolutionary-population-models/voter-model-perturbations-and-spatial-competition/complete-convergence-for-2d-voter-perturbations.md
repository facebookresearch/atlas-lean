# Complete convergence for 2D voter perturbations

This page concerns spin-flip systems on $\mathbb Z^2$ that are small perturbations of the voter model, in the critical dimension where the voter model itself clusters. It asks which laws such a system approaches as $t\to\infty$ from an arbitrary initial configuration when a coalescing-random-walk drift parameter $\Theta_3$ is positive.

**Setting.** Let $p:\mathbb Z^2\to[0,1]$ be a symmetric, irreducible random walk kernel with finite support, $p(0)=0$ and covariance matrix $\sigma^2I$ for some $\sigma>0$, and let $\mathcal N\subset\mathbb Z^2$ be a finite neighbourhood with $\mathcal N\supseteq\operatorname{supp}p$. For $\xi\in\{0,1\}^{\mathbb Z^2}$ let $f_j(x,\xi)=\sum_{y}p(y-x)\,1\{\xi(y)=j\}$ for $j=0,1$, and let $\hat\xi=1-\xi$. Write $\xi|_{x+\mathcal N}$ for the function $y\mapsto\xi(x+y)$ on $\mathcal N$, and $1_A\in\{0,1\}^{\mathcal N}$ for the indicator of $A\subset\mathcal N$. The voter model has flip rates $c^{VM}(x,\xi)=\hat\xi(x)f_1(x,\xi)+\xi(x)f_0(x,\xi)$. A *finite range voter model perturbation* is a family of translation-invariant spin-flip systems $\xi^{[\varepsilon]}$, $0<\varepsilon\le\varepsilon_0$, with rates

$$c_\varepsilon(x,\xi)=c^{VM}(x,\xi)+\varepsilon\big(\hat\xi(x)g^\varepsilon_1(\xi|_{x+\mathcal N})+\xi(x)g^\varepsilon_0(\xi|_{x+\mathcal N})\big)\ge0,$$

where $g^\varepsilon_0,g^\varepsilon_1:\{0,1\}^{\mathcal N}\to\mathbb R$ satisfy $g^\varepsilon_i\to g_i$ uniformly as $\varepsilon\to0$. Both the all-$0$ configuration $\mathbf 0$ and the all-$1$ configuration $\mathbf 1$ are traps, that is, $g^\varepsilon_1(1_\emptyset)=0$ and $g^\varepsilon_0(1_{\mathcal N})=0$. With $r^s(A)=g_1(1_A)$ for $A\subset\mathcal N$, the two-dimensional drift parameter is

$$\Theta_3=\sum_{\emptyset\ne A\subset\mathcal N}r^s(A)\big(\Theta^+(A)-\Theta^-(A)\big),$$

where $\Theta^\pm(A)$ are the following coalescing-random-walk constants. Under $\hat P$, let $\{B^x_t,x\in\mathbb Z^2\}$ be rate-one continuous-time coalescing random walks with the jump kernel $p$ above (so $\Theta^\pm$ and $\Theta_3$ depend on $p$ and $\mathcal N$). Write $B^A_t=\{B^x_t:x\in A\}$ and $\tau(A)=\inf\{t\ge0:|B^A_t|=1\}$. For nonempty, finite, disjoint $A_1,A_2,A_3\subset\mathbb Z^2$ let $\tau(A_1,A_2,A_3)=\max_i\tau(A_i)$ and $\sigma(A_1,A_2,A_3)=\inf\{t\ge0:B^{A_i}_t\cap B^{A_j}_t\ne\emptyset\text{ for some }i\ne j\}$. There is a finite $K_3(A_1,A_2,A_3)>0$ with

$$\hat P\big(\sigma(A_1,A_2,A_3)>t,\ \tau(A_1,A_2,A_3)<t\big)\sim\frac{K_3(A_1,A_2,A_3)}{(\log t)^3}\qquad(t\to\infty):$$

by time $t$ the walks started in each $A_i$ have merged into one, and no two groups have met. With $\bar{\mathcal N}=\mathcal N\cup\{0\}$ and $\mathcal P(\Gamma)$ the set of partitions $\{A_1,A_2\}$ of $\Gamma$ into two nonempty sets,

$$\Theta^+(A)=\sum_{\{A_1,A_2\}\in\mathcal P(\bar{\mathcal N}\setminus A)}K_3(A,A_1,A_2),\qquad \Theta^-(A)=\sum_{\{A_1,A_2\}\in\mathcal P(A)}K_3(\bar{\mathcal N}\setminus A,A_1,A_2)$$

(an empty sum is $0$).

A translation-invariant law $\nu$ on $\{0,1\}^{\mathbb Z^2}$ has density $1/2$ if $\nu(\xi(0)=1)=1/2$. The laws $\delta_{\mathbf 0}$ and $\delta_{\mathbf 1}$ are the point masses at $\mathbf 0$ and $\mathbf 1$. The notation $\xi_t\Rightarrow\mu$ means that the law of $\xi_t=\xi^{[\varepsilon]}_t$ converges weakly to $\mu$.

**Theorem.** Suppose $d=2$ and $\xi^{[\varepsilon]}$ is cancellative, monotone and a finite range voter model perturbation with $\Theta_3>0$. Then there is $\varepsilon_1>0$ such that for $0<\varepsilon<\varepsilon_1$ there is a translation-invariant, symmetric stationary law $\nu=\nu_{1/2}$ with density $1/2$ and infinitely many sites of each type, and for every initial configuration $\xi_0$,

$$\xi_t\Rightarrow\beta_0(\xi_0)\,\delta_{\mathbf 0}+\beta_\infty(\xi_0)\,\nu+\beta_1(\xi_0)\,\delta_{\mathbf 1}\qquad(t\to\infty),$$

where $\tau_{\mathbf 0}=\inf\{t\ge0:\xi_t=\mathbf 0\}$ and $\tau_{\mathbf 1}=\inf\{t\ge0:\xi_t=\mathbf 1\}$ are the hitting times of the all-$0$ and all-$1$ configurations $\mathbf 0,\mathbf 1$, $P_{\xi_0}$ is the law of $\xi^{[\varepsilon]}$ started at $\xi_0$, $\beta_0(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}<\infty)$, $\beta_1(\xi_0)=P_{\xi_0}(\tau_{\mathbf 1}<\infty)$ and $\beta_\infty(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}=\tau_{\mathbf 1}=\infty)$, and $\beta_\infty(\xi_0)>0$ unless $\xi_0\in\{\mathbf 0,\mathbf 1\}$. In particular $\{\delta_{\mathbf 0},\nu,\delta_{\mathbf 1}\}$ are the only extremal invariant laws.

## Expansion

In two dimensions the unperturbed voter model clusters: coalescing random walk duality makes any two sites eventually agree, so the only limits are mixtures of $\delta_{\mathbf 0}$ and $\delta_{\mathbf 1}$, and $\Theta_3=0$. Under the rescaling $x\mapsto x\sqrt N$, $t\mapsto Nt$, $\varepsilon_N\approx(\log N)^3/N$, the density of $1$'s in a perturbation converges to super-Brownian motion with drift $\Theta_2+\Theta_3$, where the drift collects the slowly decaying ($\propto1/\log t$) probabilities that neighbouring walkers have not coalesced. A positive drift means a sparse colony of one type grows, which, combined with a block comparison to supercritical oriented percolation and the cancellative (annihilating) dual, yields survival from a single site and the complete convergence theorem. For spatial Lotka–Volterra competition this gives coexistence of two species whose interspecific competition is slightly weaker than intraspecific competition, in the critical dimension where the voter model itself would cluster.

## Sources

- Ted Cox and Ed Perkins, "A complete convergence theorem for the q-voter model and other voter model perturbations in two dimensions", Electronic Journal of Probability 30 (2025), 1–86, <https://doi.org/10.1214/25-ejp1267>; numbering as in arXiv:2310.00812: Theorem 1.9.
