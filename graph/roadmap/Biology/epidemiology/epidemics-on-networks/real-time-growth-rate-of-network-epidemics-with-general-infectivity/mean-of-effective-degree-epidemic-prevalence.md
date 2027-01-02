# Mean of effective-degree epidemic prevalence

This page concerns the expected number of infectives over real time in the branching process that approximates the early Markovian SIR epidemic on a configuration-model network. It treats this number as a function of time and of the effective degree of the single initial infective.

Consider the Markovian SIR epidemic on a configuration-model network with degree $D$ (maximum degree $k_{\max} \ge 1$, mean $\mu_D > 0$, $p_k=\mathbb P(D=k)$): infection passes along each edge from an infective to a susceptible neighbour at rate $\tau > 0$, and infectives recover at rate $\gamma > 0$. Let $\tilde D$ be the size-biased degree, $\tilde p_k=\mathbb P(\tilde D=k)=\mu_D^{-1}kp_k$, and write $\mu_X=\mathbb E[X]$ for a random variable $X$, so for example $\mu_{\tilde D-2}=\mathbb E[\tilde D]-2$. As the population size tends to infinity the early epidemic is a continuous-time multitype branching process whose type $k \in \{0, 1, \dots, k_{\max}\}$ is an infective's **effective degree** (number of susceptible neighbours). A type-$k$ individual has an event at rate $\omega_k=\gamma+\tau k > 0$; it recovers with probability $\gamma/\omega_k$, and otherwise (which occurs only for $k \ge 1$) becomes type $k-1$ and creates a new infective of type $l$ with probability $\tilde p_{l+1}$.

For the process started at time $0$ from one infective of type $k$, let $Z^{(k)}_i(t)$ be the number of type-$i$ infectives at time $t$, and let $Z^{(k)}(t)=\sum_{i=0}^{k_{\max}}Z^{(k)}_i(t)$ be the number of infectives at time $t$. For the process from a given initial state, with $Z_i(t)$ type-$i$ infectives at time $t$, write $I(t)=\mathbb E\bigl[\sum_i Z_i(t)\bigr]$ for the mean prevalence and $\lambda(t)=\mathbb E\bigl[\sum_i i\,Z_i(t)\bigr]$ for the mean total effective degree of the infectives.

**Theorem (mean prevalence).** Let $r=\tau\mu_{\tilde D-2}-\gamma$ be the Malthusian parameter and $\mathbf n=(0,1,\dots,k_{\max})^\top$. If $r\neq-\gamma$, the expected number of infectives at time $t$ started from one type-$k$ infective is

$$\mathbb E\bigl[Z^{(k)}(t)\bigr]=\frac{k}{\mu_{\tilde D-2}}\bigl(e^{rt}-e^{-\gamma t}\bigr)+e^{-\gamma t}.$$

If moreover $r>-\gamma$ (equivalently $\mu_{\tilde D}>2$, since $r+\gamma=\tau(\mu_{\tilde D}-2)$), then $e^{-rt}\,\mathbb E[Z^{(k)}(t)]\to k/\mu_{\tilde D-2}$; for $r<-\gamma$ the term $e^{-\gamma t}$ dominates and $e^{-rt}\,\mathbb E[Z^{(k)}(t)]=k/\mu_{\tilde D-2}+(1-k/\mu_{\tilde D-2})e^{-(r+\gamma)t}$ diverges. Equivalently, the mean prevalence $I(t)$ and the mean total effective degree $\lambda(t)$ of the infectives obey $\dot I=\tau\lambda-\gamma I$, $\dot\lambda=r\lambda$. The mean depends on the degree distribution only through its first two moments.

## Remarks

The source's claims beyond the statement above. The source's results assume an arbitrary, but specified, initial number of infectives, rather than an initial number large enough for a central-limit approximation of the population process (Introduction).

## Sources

- F. Ball and T. House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75(3) (2017) 577–619, <https://doi.org/10.1007/s00285-016-1092-3>, PMCID PMC5532454. Eqs. (2.1)–(2.3), Eq. (3.4), Section 3, Eqs. (3.13)–(3.18).
