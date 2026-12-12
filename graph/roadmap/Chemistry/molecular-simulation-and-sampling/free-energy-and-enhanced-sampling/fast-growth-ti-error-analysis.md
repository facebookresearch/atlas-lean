# Error and Efficiency of Fast-Growth Thermodynamic Integration

For Gaussian nonequilibrium work with dissipation inversely proportional to the switching time, the mean dissipated work equals half the work variance times $\beta$, and at fixed total simulation time the fast-growth estimators have the same leading statistical error as one slow-growth switch.

Let $\beta>0$, $c>0$, and for each switching time $\tau>0$ let the work $W_\tau$ of a switch from $\lambda=0$ to $\lambda=1$ be Gaussian with mean $\Delta F+c/\tau$ and satisfy the Jarzynski equality $\mathbb{E}[e^{-\beta W_\tau}]=e^{-\beta\Delta F}$. Fix a total switching time $T>0$ and split it into $N$ independent switches of length $\tau=T/N$ with works $W_1,\dots,W_N$, sample mean $\bar W$ and sample variance $s^2$ for $N\ge2$.

(a) $\operatorname{Var}(W_\tau)=2c/(\beta\tau)$, so the mean dissipated work satisfies $\mathbb{E}W_\tau-\Delta F=\beta\operatorname{Var}(W_\tau)/2=c/\tau$.

(b) The cumulant estimator $\widehat{\Delta F}_{\mathrm{c}}=\bar W-\beta s^2/2$ is unbiased with

$$
\operatorname{Var}\big(\widehat{\Delta F}_{\mathrm{c}}\big)=\frac{2c}{\beta T}+\frac{2c^2}{\tau^2(N-1)} .
$$

At fixed $T$ this is minimized over integers $N\ge2$ at $N=2$, with value $2c/(\beta T)+8c^2/T^2$. A single slow-growth switch of length $T$, using $W_T$ as the estimate, has mean squared error $2c/(\beta T)+c^2/T^2$. Both are $2c/(\beta T)+O(T^{-2})$.

(c) The exponential (Jarzynski) estimator $-\beta^{-1}\log\big(N^{-1}\sum_ie^{-\beta W_i}\big)$ has first-order asymptotic variance, as $N\to\infty$ at fixed $\tau$,

$$
\frac{e^{2\beta c/\tau}-1}{\beta^2N}=\frac{2c}{\beta T}\cdot\frac{e^{x}-1}{x},\qquad x=\frac{2\beta c}{\tau},
$$

which exceeds $2c/(\beta T)$ for every $\tau$ and decreases to it as $\tau\to\infty$.

## Context

Fast-growth or nonequilibrium switching methods estimate free energies from many short switches; this analysis shows that in the linear-response regime splitting a fixed budget into many fast switches cannot beat slow growth in leading-order error, and it quantifies the optimal allocation.

## Depends on

None.

## Proof depends on

None.

## Expansion

For Gaussian $W$ with variance $v$, $\mathbb{E}e^{-\beta W}=e^{-\beta\mathbb{E}W+\beta^2v/2}$, so the Jarzynski equality forces $\mathbb{E}W-\Delta F=\beta v/2$, which gives (a). For Gaussian samples, $\bar W$ and $s^2$ are independent, $\mathbb{E}s^2=v$ and $\operatorname{Var}(s^2)=2v^2/(N-1)$, which gives the variance in (b) after substituting $v=2c/(\beta\tau)$ and $N\tau=T$; the second term equals $2c^2/(\tau(T-\tau))$, minimized over $\tau\le T/2$ at $\tau=T/2$. Part (c) is the delta method for the logarithm of a sample mean with $\operatorname{Var}(e^{-\beta W})/(\mathbb{E}e^{-\beta W})^2=e^{\beta^2v}-1$, and $(e^x-1)/x$ is increasing with limit $1$ at $0$. The prerequisites are Gaussian moment generating functions, Cochran's theorem for sample mean and variance, and the delta method.

## Sources

- G. Hummer, Fast-growth thermodynamic integration: Error and efficiency analysis, J. Chem. Phys. 114 (2001) 7330-7337. [doi:10.1063/1.1363668](https://doi.org/10.1063/1.1363668)
- M. de Koning, A. Antonelli, S. Yip, Optimized free-energy evaluation using a single reversible-scaling simulation, Phys. Rev. Lett. 83 (1999) 3973-3977. [doi:10.1103/PhysRevLett.83.3973](https://doi.org/10.1103/PhysRevLett.83.3973)
