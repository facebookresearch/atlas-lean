# Andrieu-Doucet-Holenstein exactness of particle MCMC

Replacing the likelihood in a Metropolis-Hastings chain by the unbiased particle filter estimate, or running Gibbs moves with conditional sequential Monte Carlo, leaves the exact joint posterior of parameters and states invariant for any number of particles.

**Theorem (Andrieu–Doucet–Holenstein).** Consider a state-space model with parameter $\theta$, latent states $x_{1:T}$, observations $y_{1:T}$, and posterior $p(\theta,x_{1:T}\mid y_{1:T})$. Fix $N\ge1$ and an SMC algorithm for $p_\theta(x_{1:T}\mid y_{1:T})$ whose observation densities $g_\theta(y_t\mid x_t)$ are positive and whose proposal densities $q_\theta$ are positive exactly where the corresponding transition (or initial) densities are, so that every incremental weight is positive, multinomial resampling at every step, and output: the likelihood estimate $\hat Z_\theta=\prod_{t\le T}\frac1N\sum_kw_t^k$ and a path $X^*_{1:T}$ drawn from the final weighted particle system by tracing ancestors. Then for every bounded $f$,

$$
E\bigl[\hat Z_\theta\,f(X^*_{1:T})\bigr]=p_\theta(y_{1:T})\,E\bigl[f(X_{1:T})\mid\theta,y_{1:T}\bigr],
$$

the expectation on the left being over all variables simulated by the SMC algorithm. Consequently:

1. (Particle marginal Metropolis–Hastings) The chain on $(\theta,\text{all SMC variables})$ that proposes $\theta'\sim q(\theta,\cdot)$, runs the SMC algorithm at $\theta'$ and accepts with probability $\min\{1,\hat Z_{\theta'}p(\theta')q(\theta',\theta)/(\hat Z_\theta p(\theta)q(\theta,\theta'))\}$ keeps $(\theta,X^*_{1:T})$ with marginal invariant law $p(\theta,x_{1:T}\mid y_{1:T})$; its $\theta$-marginal is the pseudo-marginal chain of the graph's exactness theorem.
2. (Particle Gibbs) Alternating $\theta\sim p(\theta\mid x_{1:T},y_{1:T})$ with conditional SMC, which runs the SMC algorithm with the current path fixed as one particle (its ancestral line retained at every resampling) and then draws a new path from the final weighted system, leaves $p(\theta,x_{1:T}\mid y_{1:T})$ invariant for every $N\ge1$.

For $N=1$, conditional SMC returns the current path, so particle Gibbs is invariant but never updates the states; useful mixing requires $N\ge2$, in practice $N$ growing with $T$. Taking $f\equiv1$ in the path identity recovers [unbiasedness of the normalizing-constant estimate](../../monte-carlo-and-importance-sampling/smc-sampler-unbiasedness-of-the-normalizing-cons.md), which alone does not give the joint path statement.

## Expansion

Write the SMC algorithm's joint law $\psi_\theta$ of all particles $x^{1:N}_{1:T}$ and ancestor indices $a^{1:N}_{1:T-1}$ explicitly, as products of proposal densities and multinomial resampling probabilities $\bar w_{t-1}^{a}$, where $\bar w_t^i=w_t^i/\sum_lw_t^l$ and the $w_t^i$ are the positive incremental weights. For an index $k$ with ancestral line $b_{1:T}$ ($b_T=k$), define the extended target $\tilde\pi(\theta,k,x,a)$ as $p(\theta,x^{b}_{1:T}\mid y)/N^T$ times $\psi_\theta(x,a)$ divided by the proposal and resampling factors along that line. Cancelling these factors and writing $p(\theta,x^b_{1:T}\mid y)$ as $p(\theta)/p(y)$ times the proposal densities along the line times $\prod_tw_t^{b_t}$ gives

$$
\frac{\tilde\pi(\theta,k,x,a)}{p(\theta)\psi_\theta(x,a)}=\frac{\prod_{t\le T}w_t^{b_t}}{p(y)\,N^T\prod_{t<T}\bar w_t^{b_t}}=\frac{\hat Z_\theta\,\bar w_T^k}{p(y)} .
$$

Summing over $k$ with no further weights gives the marginal $p(\theta)\hat Z_\theta\psi_\theta/p(y)$ of $\tilde\pi$ in $(\theta,x,a)$, and the conditional law of $k$ given $(\theta,x,a)$ under $\tilde\pi$ is $\bar w_T^k$, which is how $X^*$ is selected. Hence $p(\theta)E_{\psi_\theta}[\hat Z_\theta f(X^*_{1:T})]/p(y)=\int f(x^{b}_{1:T})\,d\tilde\pi(\cdot\mid\theta)\,p(\theta\mid y)$, and since the marginal of $\tilde\pi$ in $(\theta,x^b_{1:T})$ is $p(\theta,x_{1:T}\mid y)$, this equals $p(\theta\mid y)E[f(X_{1:T})\mid\theta,y]$; multiplying by $p(y)/p(\theta)$ and using $p(y)p(\theta\mid y)/p(\theta)=p_\theta(y)$ gives the path identity. Deduce that PMMH is a Metropolis–Hastings chain for $\tilde\pi$, whose $\theta$-marginal is the pseudo-marginal chain, and that particle Gibbs is a sequence of partially collapsed Gibbs steps for $\tilde\pi$.

## Depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Proof depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)
- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)

## Sources

- C. Andrieu, A. Doucet and R. Holenstein, *Particle Markov chain Monte Carlo methods*, Journal of the Royal Statistical Society Series B 72(3) (2010), 269–342, <https://doi.org/10.1111/j.1467-9868.2009.00736.x>.
