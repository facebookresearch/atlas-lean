# Peskun Ordering of Reversible Markov Chains

If two Markov kernels are reversible with respect to the same distribution and one dominates the other off the diagonal, then the dominating kernel has smaller or equal asymptotic variance for every square-integrable observable; hence the Metropolis acceptance rule is optimal among Hastings rules.

Let $(E,\mathcal{E})$ be a measurable space and $\pi$ a probability measure on it, with $\{x\} \in \mathcal{E}$ for all $x \in E$. Let $P_1$ and $P_2$ be Markov kernels on $E$, both reversible with respect to $\pi$, meaning $\pi(dx)P_k(x,dy) = \pi(dy)P_k(y,dx)$ as measures on $E\times E$ for $k = 1,2$. Assume Peskun domination: for every $x \in E$ and every $A \in \mathcal{E}$,

$$
P_1(x, A\setminus\{x\}) \ge P_2(x, A\setminus\{x\}) .
$$

For $f \in L^2(\pi)$ and a stationary chain $(X_n)_{n\ge 1}$ with kernel $P$ and $X_1 \sim \pi$, define the asymptotic variance

$$
v(f,P) = \lim_{n\to\infty} n\,\mathrm{Var}\!\left(\frac{1}{n}\sum_{i=1}^n f(X_i)\right) \in [0,\infty],
$$

which exists for reversible $P$. Then $v(f,P_1) \le v(f,P_2)$ for every $f \in L^2(\pi)$.

Corollary: let $\pi$ have a positive density, also written $\pi$, with respect to a $\sigma$-finite measure $\lambda$, and let $q(x,y)$ be a proposal density with respect to $\lambda$, positive whenever $q(y,x)$ is. Among Hastings acceptance functions $\alpha(x,y) \in [0,1]$ for which the resulting Metropolis-Hastings kernel is $\pi$-reversible, the Metropolis choice $\alpha_{\mathrm{M}}(x,y) = \min\left\{1, \frac{\pi(y)q(y,x)}{\pi(x)q(x,y)}\right\}$ satisfies $\alpha(x,y) \le \alpha_{\mathrm{M}}(x,y)$ pointwise wherever $\pi(x)q(x,y) > 0$, so the Metropolis kernel Peskun-dominates every such kernel and minimizes the asymptotic variance for every $f \in L^2(\pi)$.

## Context

Peskun ordering is the basic comparison principle for Markov chain Monte Carlo efficiency used throughout computational statistical mechanics. It justifies the Metropolis acceptance rule and underlies comparisons of samplers such as Gibbs versus Metropolized Gibbs.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reversibility makes $P_1$ and $P_2$ self-adjoint contractions on $L^2(\pi)$, and for centered $f$ the spectral theorem gives $v(f,P) = \int_{[-1,1]}\frac{1+\lambda}{1-\lambda}\,\mathcal{E}_f^P(d\lambda)$, with values in $[0,\infty]$. Peskun domination says $P_2 - P_1$ is a nonnegative off-diagonal kernel minus a compensating diagonal term, which implies $\langle f, (I - P_1)f\rangle_\pi \ge \langle f, (I - P_2)f\rangle_\pi$ for all $f$, i.e. $I - P_1 \ge I - P_2$ as quadratic forms. Operator monotonicity of $t \mapsto -t^{-1}$, applied to $I - \theta P_k$ for $\theta \in (0,1)$, gives $\langle f, (I-\theta P_1)^{-1}f\rangle \le \langle f,(I-\theta P_2)^{-1}f\rangle$, and letting $\theta \uparrow 1$ by monotone convergence yields the ordering of asymptotic variances. The corollary follows because reversibility forces $\alpha(x,y)\pi(x)q(x,y) = \alpha(y,x)\pi(y)q(y,x)$ with both values at most one. Prerequisites include the spectral theorem for self-adjoint contractions, the spectral formula for asymptotic variance, and operator monotonicity of inversion.

## Sources

- [P. H. Peskun, Optimum Monte-Carlo sampling using Markov chains, Biometrika 60 (1973) 607-612](https://doi.org/10.1093/biomet/60.3.607)
- [L. Tierney, A note on Metropolis-Hastings kernels for general state spaces, Ann. Appl. Probab. 8 (1998) 1-9](https://doi.org/10.1214/aoap/1027961031)
