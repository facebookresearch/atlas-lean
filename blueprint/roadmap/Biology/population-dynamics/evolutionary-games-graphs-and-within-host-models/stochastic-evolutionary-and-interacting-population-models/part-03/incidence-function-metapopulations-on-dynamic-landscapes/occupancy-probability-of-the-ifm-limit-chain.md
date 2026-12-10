# Occupancy probability of the IFM limit chain

This page concerns the limit Markov chain that describes one habitat patch of a large metapopulation in the incidence function model (IFM) with Markovian landscape dynamics. It asks for the probability that this patch is occupied, given its current characteristic and its location.

**Setting.** Habitat patch $i$ has a fixed location $z_i\in\Omega\subset\mathbb R^d$ and a time-varying characteristic $\theta_{i,t}$ in a finite set $\Theta$. The characteristic evolves as a Markov chain with transition kernel $P$, which is a transition probability matrix $(P_{\theta\eta})$ on $\Theta$. The location has density $\zeta$ on $\Omega$, and $\theta_{i,0}$ is independent of $z_i$. The characteristic determines a local survival probability $s(\theta)\in[0,1]$ and a patch weight $a(\theta)\ge0$. The dispersal kernel is $D(z,\tilde z)=e^{-\alpha\|z-\tilde z\|}$, with $\alpha>0$ and $\|\cdot\|$ the Euclidean norm on $\mathbb R^d$. The function $f(\cdot;\theta):[0,\infty)\to[0,1]$ is the colonization function.

Assume that the landscape chain is irreducible, aperiodic and stationary with invariant law $\pi$, a probability distribution $(\pi_\theta)$ on $\Theta$ with $\pi P=\pi$. So $\theta_{i,0}$ has law $\pi$.

Let $P^\ast$ be the **dual** transition matrix of $P$ with respect to $\pi$, that is, $\pi_iP_{ij}=\pi_jP^\ast_{ji}$ for all $i,j\in\Theta$. Integrals over the finite set $\Theta$ are sums: $\int_\Theta g(\eta)\,\pi(d\eta)=\sum_{\eta\in\Theta}g(\eta)\pi_\eta$ and $\int_\Theta g(\eta)\,P^\ast(\theta,d\eta)=\sum_{\eta\in\Theta}P^\ast_{\theta\eta}g(\eta)$.

**Limit chain.** Let $q_0:\Theta\times\Omega\to[0,1]$, and define recursively

$$\psi_t(z)=\int_\Omega D(z,\tilde z)\Bigl(\int_\Theta a(\theta)\,q_t(\theta,\tilde z)\,\pi(d\theta)\Bigr)\zeta(\tilde z)\,d\tilde z,$$

$$q_{t+1}(\theta,z)=\int_\Theta\Bigl[s(\eta)\,q_t(\eta,z)+f(\psi_t(z);\eta)\bigl(1-q_t(\eta,z)\bigr)\Bigr]P^\ast(\theta,d\eta).$$

The limit chain is the Markov chain $(X_{i,t},\theta_{i,t},z_i)$, where $X_{i,t}\in\{0,1\}$ is the occupancy of patch $i$ at time $t$. In this chain, $z_i$ stays fixed and $\theta_{i,t}$ evolves by $P$ independently of the occupancy. The initial occupancy satisfies $\mathbb P(X_{i,0}=1\mid\theta_{i,0}=\theta,z_i=z)=q_0(\theta,z)$. The occupancy changes with $\mathbb P(X_{i,t+1}=1\mid X_{i,t},\theta_{i,t}=\theta,z_i)=s(\theta)X_{i,t}+f(\psi_t(z_i);\theta)(1-X_{i,t})$.

**Theorem.** For this limit chain, $\mathbb P(X_{i,t}=1\mid\theta_{i,t}=\theta,z_i=z)=q_t(\theta,z)$ for every $t\ge0$. Thus $q_t$ is the occupancy probability of a patch at $z$ with characteristic $\theta$.

## Expansion

The dual kernel appears because $q_t(\theta,z)$ conditions on the current characteristic. To update it, one must look backwards in time to the previous characteristic. Under stationarity, the conditional law of that previous characteristic given $\theta_{t+1}=\theta$ is exactly $P^\ast(\theta,\cdot)$.

## Sources

- R. McVinish, P. K. Pollett, Y. S. Chan, "A metapopulation model with Markovian landscape dynamics", arXiv (2014). Theorem 3.3 (Section 3). <https://doi.org/10.48550/arXiv.1412.0719>. Published version: Theoretical Population Biology 112 (2016), 80–96, <https://doi.org/10.1016/j.tpb.2016.08.005>; the locator refers to the arXiv version.
