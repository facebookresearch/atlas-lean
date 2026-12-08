# Complete convergence for the q-voter model

This page concerns the $q$-voter model on $\mathbb Z^d$ for $d=2,3,4$ with a small neighbourhood, where a voter flips at the $q$-th power of the fraction of disagreeing neighbours. It asks which laws the model approaches as $t\to\infty$ from an arbitrary initial configuration when $q$ is slightly below $1$.

**Setting.** Let $d\in\{2,3,4\}$ and let $\mathcal N\subset\mathbb Z^d$ be a finite symmetric neighbourhood of $0$ ($0\notin\mathcal N$) generating $\mathbb Z^d$ with $\sum_{z\in\mathcal N}z_iz_j/|\mathcal N|=\delta_{ij}\sigma^2$ for some $\sigma>0$, where $|\mathcal N|$ is the number of elements of $\mathcal N$. The uniform kernel is $p=1_{\mathcal N}/|\mathcal N|$. For $\xi\in\{0,1\}^{\mathbb Z^d}$ and $j=0,1$ let $f_j(x,\xi)=|\mathcal N|^{-1}\#\{y\in\mathcal N:\xi(x+y)=j\}$, and let $\hat\xi=1-\xi$. For $q\in(0,1)$ the $q$-voter model is the spin-flip system $\xi_t$ on $\{0,1\}^{\mathbb Z^d}$ with flip rates $c^{(q)}(x,\xi)=\hat\xi(x)f_1(x,\xi)^q+\xi(x)f_0(x,\xi)^q$. For $q=1$ it is the voter model.

Let $\mathbf 0$ and $\mathbf 1$ be the all-$0$ and all-$1$ configurations, and let $\delta_{\mathbf 0},\delta_{\mathbf 1}$ be the point masses at them. Let $\tau_{\mathbf 0}=\inf\{t\ge0:\xi_t=\mathbf 0\}$ and $\tau_{\mathbf 1}=\inf\{t\ge0:\xi_t=\mathbf 1\}$ be their hitting times, and let $P_{\xi_0}$ be the law of the process started at $\xi_0$. Set $\beta_0(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}<\infty)$, $\beta_1(\xi_0)=P_{\xi_0}(\tau_{\mathbf 1}<\infty)$ and $\beta_\infty(\xi_0)=P_{\xi_0}(\tau_{\mathbf 0}=\tau_{\mathbf 1}=\infty)$. A translation-invariant law $\nu$ on $\{0,1\}^{\mathbb Z^d}$ has density $1/2$ if $\nu(\xi(0)=1)=1/2$. The notation $\xi_t\Rightarrow\mu$ means that the law of $\xi_t$ converges weakly to $\mu$.

**Theorem.** Say that complete convergence with coexistence holds for a spin-flip system $\xi_t$ on $\{0,1\}^{\mathbb Z^d}$ if there is a translation-invariant, symmetric stationary law $\nu=\nu_{1/2}$ with density $1/2$ and infinitely many sites of each type, such that for every initial configuration $\xi_0$,

$$\xi_t\Rightarrow\beta_0(\xi_0)\,\delta_{\mathbf 0}+\beta_\infty(\xi_0)\,\nu+\beta_1(\xi_0)\,\delta_{\mathbf 1}\qquad(t\to\infty),$$

and $\beta_\infty(\xi_0)>0$ unless $\xi_0\in\{\mathbf 0,\mathbf 1\}$. For the $q$-voter model (uniform kernel) with $|\mathcal N|\le8$ in $d=2,3,4$ this holds for all $q\in(q_c,1)$ with some $q_c<1$.

## Expansion

In two dimensions the unperturbed voter model clusters: coalescing random walk duality makes any two sites eventually agree, so the only limits are mixtures of $\delta_{\mathbf 0}$ and $\delta_{\mathbf 1}$.

## Sources

- Ted Cox and Ed Perkins, "A complete convergence theorem for the q-voter model and other voter model perturbations in two dimensions", Electronic Journal of Probability 30 (2025), 1–86, <https://doi.org/10.1214/25-ejp1267>; numbering as in arXiv:2310.00812: Theorem 1.1.
