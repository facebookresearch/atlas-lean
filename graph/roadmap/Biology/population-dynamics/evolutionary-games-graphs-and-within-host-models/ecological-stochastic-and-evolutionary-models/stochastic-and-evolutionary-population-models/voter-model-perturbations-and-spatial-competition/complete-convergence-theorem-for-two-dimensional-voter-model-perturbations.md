# Complete convergence theorem for two-dimensional voter model perturbations

**Setting.** Let $p:\mathbb Z^d\to[0,1]$ ($d\ge2$) be a symmetric, irreducible random walk kernel with finite support, $p(0)=0$ and covariance matrix $\sigma^2I$ for some $\sigma>0$, and let $\mathcal N\subset\mathbb Z^d$ be a finite neighbourhood with $\mathcal N\supseteq\operatorname{supp}p$. For $\xi\in\{0,1\}^{\mathbb Z^d}$ let $f_j(x,\xi)=\sum_{y}p(y-x)\,1\{\xi(y)=j\}$ and $\hat\xi=1-\xi$. The main example is the uniform kernel $p=1_{\mathcal N}/|\mathcal N|$ on a finite symmetric neighbourhood $\mathcal N$ of $0$ ($0\notin\mathcal N$) generating $\mathbb Z^d$ with $\sum_{z\in\mathcal N}z_iz_j/|\mathcal N|=\delta_{ij}\sigma^2$, for which $f_j(x,\xi)=|\mathcal N|^{-1}\#\{y\in\mathcal N:\xi(x+y)=j\}$. The voter model has flip rates $c^{VM}(x,\xi)=\hat\xi(x)f_1(x,\xi)+\xi(x)f_0(x,\xi)$. A *finite range voter model perturbation* is a family of translation-invariant spin-flip systems $\xi^{[\varepsilon]}$, $0<\varepsilon\le\varepsilon_0$, with rates

$$c_\varepsilon(x,\xi)=c^{VM}(x,\xi)+\varepsilon\big(\hat\xi(x)g^\varepsilon_1(\xi|_{x+\mathcal N})+\xi(x)g^\varepsilon_0(\xi|_{x+\mathcal N})\big)\ge0,$$

where $g^\varepsilon_i\to g_i$ uniformly and both all-$0$ and (in $d=2$) all-$1$ are traps. Examples are the $q$-voter model $c^{(q)}=\hat\xi f_1^q+\xi f_0^q$ with $q=1-\varepsilon$ (for the uniform kernel on $\mathcal N$), and the Neuhauser–Pacala spatial Lotka–Volterra competition model

$$c^{LV}(x,\xi)=c^{VM}(x,\xi)+\hat\xi(x)(\alpha_0-1)f_1(x,\xi)^2+\xi(x)(\alpha_1-1)f_0(x,\xi)^2$$

with interspecific competition parameters $\alpha_i=1-\varepsilon+O(\varepsilon/\log^2(1/\varepsilon))$. With $r^s(A)=g_1(1_A)$ for $A\subset\mathcal N$, the two-dimensional drift parameter is

$$\Theta_3=\sum_{\emptyset\ne A\subset\mathcal N}r^s(A)\big(\Theta^+(A)-\Theta^-(A)\big),$$

where $\Theta^\pm(A)$ are the following coalescing-random-walk constants. Under $\hat P$, let $\{B^x_t,x\in\mathbb Z^2\}$ be rate-one continuous-time coalescing random walks with the jump kernel $p$ above (so $\Theta^\pm$ and $\Theta_3$ depend on $p$ and $\mathcal N$), write $B^A_t=\{B^x_t:x\in A\}$ and $\tau(A)=\inf\{t\ge0:|B^A_t|=1\}$, and for nonempty, finite, disjoint $A_1,A_2,A_3\subset\mathbb Z^2$ let $\tau(A_1,A_2,A_3)=\max_i\tau(A_i)$ and $\sigma(A_1,A_2,A_3)=\inf\{t\ge0:B^{A_i}_t\cap B^{A_j}_t\ne\emptyset\text{ for some }i\ne j\}$. There is a finite $K_3(A_1,A_2,A_3)>0$ with

$$\hat P\big(\sigma(A_1,A_2,A_3)>t,\ \tau(A_1,A_2,A_3)<t\big)\sim\frac{K_3(A_1,A_2,A_3)}{(\log t)^3}\qquad(t\to\infty):$$

by time $t$ the walks started in each $A_i$ have merged into one, and no two groups have met. With $\bar{\mathcal N}=\mathcal N\cup\{0\}$ and $\mathcal P(\Gamma)$ the set of partitions $\{A_1,A_2\}$ of $\Gamma$ into two nonempty sets,

$$\Theta^+(A)=\sum_{\{A_1,A_2\}\in\mathcal P(\bar{\mathcal N}\setminus A)}K_3(A,A_1,A_2),\qquad \Theta^-(A)=\sum_{\{A_1,A_2\}\in\mathcal P(A)}K_3(\bar{\mathcal N}\setminus A,A_1,A_2)$$

(an empty sum is $0$).

**Theorem (complete convergence with coexistence).** Suppose $d=2$ and $\xi^{[\varepsilon]}$ is cancellative, monotone and a finite range voter model perturbation with $\Theta_3>0$. Then there is $\varepsilon_1>0$ such that for $0<\varepsilon<\varepsilon_1$ there is a translation-invariant, symmetric stationary law $\nu=\nu_{1/2}$ with density $1/2$ and infinitely many sites of each type, and for every initial configuration $\xi_0$,

$$\xi_t\Rightarrow\beta_0(\xi_0)\,\delta_{\mathbf 0}+\beta_\infty(\xi_0)\,\nu+\beta_1(\xi_0)\,\delta_{\mathbf 1}\qquad(t\to\infty),$$

where $\tau_{\mathbf 0}=\inf\{t\ge0:\xi_t=\mathbf 0\}$ and $\tau_{\mathbf 1}=\inf\{t\ge0:\xi_t=\mathbf 1\}$ are the hitting times of the all-$0$ and all-$1$ configurations $\mathbf 0,\mathbf 1$, $P_{\xi_0}$ is the law of $\xi^{[\varepsilon]}$ started at $\xi_0$, $\beta_0(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}<\infty)$, $\beta_1(\xi_0)=P_{\xi_0}(\tau_{\mathbf 1}<\infty)$ and $\beta_\infty(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}=\tau_{\mathbf 1}=\infty)$, and $\beta_\infty(\xi_0)>0$ unless $\xi_0\in\{\mathbf 0,\mathbf 1\}$. In particular $\{\delta_{\mathbf 0},\nu,\delta_{\mathbf 1}\}$ are the only extremal invariant laws. For the $q$-voter model (uniform kernel) with $|\mathcal N|\le8$ in $d=2,3,4$ this holds for all $q\in(q_c,1)$ with some $q_c<1$.

## Expansion

In two dimensions the unperturbed voter model clusters: coalescing random walk duality makes any two sites eventually agree, so the only limits are mixtures of $\delta_{\mathbf 0}$ and $\delta_{\mathbf 1}$, and $\Theta_3=0$. Under the rescaling $x\mapsto x\sqrt N$, $t\mapsto Nt$, $\varepsilon_N\approx(\log N)^3/N$, the density of $1$'s in a perturbation converges to super-Brownian motion with drift $\Theta_2+\Theta_3$, where the drift collects the slowly decaying ($\propto1/\log t$) probabilities that neighbouring walkers have not coalesced. A positive drift means a sparse colony of one type grows, which, combined with a block comparison to supercritical oriented percolation and the cancellative (annihilating) dual, yields survival from a single site and the complete convergence theorem. For spatial Lotka–Volterra competition this gives coexistence of two species whose interspecific competition is slightly weaker than intraspecific competition, in the critical dimension where the voter model itself would cluster.

## Sources

- Ted Cox and Ed Perkins, "A complete convergence theorem for the q-voter model and other voter model perturbations in two dimensions", Electronic Journal of Probability 30 (2025), 1–86, <https://doi.org/10.1214/25-ejp1267>; numbering as in arXiv:2310.00812: Section 1.2 (hitting times and $\beta_0,\beta_1,\beta_\infty$), Theorem 1.1, Corollary 1.2, Section 1.3 (the kernel $p$), Proposition 1.6, the definition (1.10) of $\Theta^\pm$, Definition 1.8, Theorem 1.9, Theorem 1.11 and the Lotka–Volterra example of Section 3.
