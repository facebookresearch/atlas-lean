# Variance of effective-degree epidemic prevalence

This page concerns the variance over real time of the number of infectives in the branching process that approximates the early Markovian SIR epidemic on a configuration-model network. The process starts from one infective of a given effective degree, and the page also treats the variance relative to the squared mean at large times.

Consider the Markovian SIR epidemic on a configuration-model network with degree $D$ (maximum degree $k_{\max} \ge 1$, mean $\mu_D > 0$, $p_k=\mathbb P(D=k)$): infection passes along each edge from an infective to a susceptible neighbour at rate $\tau > 0$, and infectives recover at rate $\gamma > 0$. Let $\tilde D$ be the size-biased degree, $\tilde p_k=\mathbb P(\tilde D=k)=\mu_D^{-1}kp_k$, and write $\mu_X=\mathbb E[X]$ for a random variable $X$, so for example $\mu_{\tilde D-1}=\mathbb E[\tilde D]-1$, $\mu_{\tilde D-2}=\mathbb E[\tilde D]-2$ and $\mu_{(\tilde D-2)^2}=\mathbb E[(\tilde D-2)^2]$. As the population size tends to infinity the early epidemic is a continuous-time multitype branching process whose type $k \in \{0, 1, \dots, k_{\max}\}$ is an infective's **effective degree** (number of susceptible neighbours). A type-$k$ individual has an event at rate $\omega_k=\gamma+\tau k > 0$; it recovers with probability $\gamma/\omega_k$, and otherwise (which occurs only for $k \ge 1$) becomes type $k-1$ and creates a new infective of type $l$ with probability $\tilde p_{l+1}$.

Let $r=\tau\mu_{\tilde D-2}-\gamma$ be the Malthusian parameter. For the process started at time $0$ from one infective of type $k$, let $Z^{(k)}(t)$ be the number of infectives at time $t$, and write $\operatorname{var}$ for variance. Here $\alpha_0(t)$, $\alpha_1(t)$ and $\alpha_2(t)$ denote coefficient functions of $t$ alone, not depending on $k$. Each is a finite sum of exponential terms $e^{ct}$, times a polynomial in $t$ only where a denominator in the closed form vanishes, and its rates $c$ and coefficients depend only on $\tau$, $\gamma$ and the first three moments of $D$.

**Theorem (variance).** The variance of $Z^{(k)}(t)$ has the closed form $\alpha_0(t)+\alpha_1(t)k+\alpha_2(t)k^2$ with explicit exponential-polynomial coefficients; for $r>0$ and $k\ge 1$ its asymptotic squared coefficient of variation is

$$\lim_{t\to\infty}\frac{\operatorname{var}(Z^{(k)}(t))}{\mathbb E[Z^{(k)}(t)]^2}=\frac{1}{2\mu_{\tilde D-1}\tau-\gamma}\Bigl[\gamma+\frac{2\tau\mu_{\tilde D-1}\bigl(\mu_{(\tilde D-2)^2}\tau+\gamma\bigr)}{kr}\Bigr],$$

which depends on the first three moments of $D$.

## Expansion

Let $\mathbf 1$ be the vector of ones, $\mathbf n=(0,1,\dots,k_{\max})^\top$, and $\boldsymbol\Omega$ the rate matrix of the branching process with entries $\Omega_{kl}=\tau k(\delta_{l,k-1}+\tilde p_{l+1})-\omega_k\delta_{kl}$, where $\delta$ is the Kronecker delta, so that $\boldsymbol\Omega\mathbf 1=\tau\mathbf n-\gamma\mathbf 1$ and $\boldsymbol\Omega\mathbf n=r\mathbf n$. The variance follows from the standard integral representation of second moments of Markov branching processes, in which the two-dimensional invariant subspace spanned by $\mathbf 1$ and $\mathbf n$, extended by $\mathbf n_2=(i^2)_i$, keeps everything explicit. These results hold for any number of initial infectives, not only in the large-outbreak regime.

## Sources

- F. Ball and T. House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75(3) (2017) 577–619, <https://doi.org/10.1007/s00285-016-1092-3>, PMCID PMC5532454. Section 4, Eqs. (4.4)–(4.8).
