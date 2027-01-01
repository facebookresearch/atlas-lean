# Zig-Zag process: invariance and exact subsampling

The Zig-Zag process is a piecewise deterministic sampler that leaves the target invariant, and remains exactly invariant when its switching decisions use one randomly chosen data term, simulated by Poisson thinning.

**Theorem (Bierkens–Fearnhead–Roberts).** Let $\Psi\in C^1(\mathbb{R}^d)$ with $\int e^{-\Psi}<\infty$, and consider the Zig-Zag process $(\Xi_t,\Theta_t)$ on $\mathbb{R}^d\times\{-1,1\}^d$ with $\dot\Xi_t=\Theta_t$, flipping the $i$-th velocity component at rate $\lambda_i(\xi,\theta)$. If

$$
\lambda_i(\xi,\theta)-\lambda_i(\xi,F_i\theta)=\theta_i\,\partial_i\Psi(\xi)\qquad\text{for all }(\xi,\theta),\ i\le d,
$$

where $F_i$ flips the $i$-th component (for example $\lambda_i=(\theta_i\partial_i\Psi)^++\gamma_i$ with $\gamma_i\ge0$ continuous and independent of $\theta_i$), then the law with density proportional to $e^{-\Psi(\xi)}$ times the uniform law on $\{-1,1\}^d$ is invariant. Suppose moreover $\partial_i\Psi=\frac1n\sum_{j=1}^nE_i^j$ for continuous functions $E_i^j$, and let $M_i$ be continuous functions with $(\theta_iE_i^j(\xi+\theta t))^+\le M_i(t)$ for all $i,j,t$ along each trajectory. If proposed switching times are generated from the rates $M_i$, and at a proposed time for component $i_0$ a uniform index $J$ is drawn and the switch accepted with probability $(\theta_{i_0}E^J_{i_0})^+/M_{i_0}$, the resulting process is a Zig-Zag process with rates $\lambda_i=\frac1n\sum_j(\theta_iE_i^j)^+$, which satisfy the condition above; hence its invariant law is the same.

With control variates $E_i^j(\xi)=\partial_i\Psi(\hat\xi)+\partial_i\Psi^j(\xi)-\partial_i\Psi^j(\hat\xi)$ around a reference point $\hat\xi$, the source argues by a scaling analysis (posterior concentrating at rate $n^{-1/2}$, $\hat\xi$ within $O(n^{-1/2})$ of the mode, uniform Lipschitz bounds on $\partial_i\Psi^j$, and envelopes $M_i$ whose mean stays bounded over a unit of process time) that the expected number of proposed switches per unit of process time is $O(1)$ in $n$. That is a statement about cost per unit process time in this regime, not about effective sample size, which also requires mixing bounds.

## Expansion

Define piecewise deterministic Markov processes and their extended generators, and verify $\int\mathcal{L}g\,d(\pi\otimes\mathrm{Unif})=0$ for smooth compactly supported $g$, which reduces to the identity $\lambda_i(x,\theta)-\lambda_i(x,F_i\theta)=\theta_i\partial_iU(x)$. Show that averaging the subsampled switching rate over $J$ yields a rate that still satisfies this identity in expectation, which suffices for invariance. Analyze the cost of thinning with control variates under a Bernstein–von Mises-type concentration of the posterior.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bierkens, P. Fearnhead and G. Roberts, *The Zig-Zag process and super-efficient sampling for Bayesian analysis of big data*, Annals of Statistics 47(3) (2019), 1288–1320, <https://doi.org/10.1214/18-AOS1715>.
