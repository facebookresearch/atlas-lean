# Log density of the power posterior for Poisson NMF

Let $\Theta$ be a measurable space
with a measure $\nu$, $\pi_0 : \Theta \to [0, \infty]$ a prior density with respect to $\nu$, and
let each $\theta \in \Theta$ determine Poisson NMF parameters: loadings $L(\theta)$ and
signatures $R(\theta)$. For every count matrix $X$, power $\xi \in [0, 1]$ and
$\theta \in \Theta$, in the extended reals $[-\infty, \infty]$, with $\log 0 = -\infty$,
$\log \infty = \infty$, $-\infty + \infty = -\infty$ and $0 \cdot (-\infty) = 0$,

$$\log \pi_\xi(\theta \mid X) = -\log Z_\xi(X) + \log \pi_0(\theta)
  + \xi \sum_{j \in J} \sum_{i \in I}
    \log \mathrm{Poisson}\Big(X_{ji} \,\Big|\, \sum_{k \in K} L_{jk}(\theta) R_{ki}(\theta)\Big),$$

where $Z_\xi(X)$ is the normalizing constant, which does not depend on $\theta$.
