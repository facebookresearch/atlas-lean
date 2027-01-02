# Andrieu-Vihola convex order for pseudo-marginal MCMC

Pseudo-marginal Metropolis-Hastings algorithms are ordered by the convex order of their likelihood estimators: less variable unbiased estimators give asymptotic variances that are no larger for every square-integrable test function of $\theta$.

**Theorem (Andrieu–Vihola).** Let $\pi$ be a target on $\Theta$, $q$ a proposal kernel, and for $i=1,2$ let $Q_{\theta}^{(i)}$ be laws of nonnegative weights $W$ with $E[W]=1$ for every $\theta$, so that the pseudo-marginal Metropolis–Hastings kernel $P^{(i)}$, which uses the likelihood estimate $W\,L(\theta)$, has $\theta$-marginal invariant law $\pi$. If for every $\theta$ the weight law $Q^{(1)}_\theta$ is dominated by $Q^{(2)}_\theta$ in the convex order, that is

$$
E_{Q^{(1)}_\theta}[\phi(W)]\le E_{Q^{(2)}_\theta}[\phi(W)]\qquad\text{for every convex }\phi:[0,\infty)\to\mathbb{R},
$$

then for every $f\in L^2(\pi)$ the asymptotic variances of ergodic averages of $f(\theta_k)$ satisfy $v(f,P^{(1)})\le v(f,P^{(2)})$. In particular, averaging $N$ i.i.d. unbiased weights gives asymptotic variances nonincreasing in $N$, and the exact marginal Metropolis–Hastings algorithm ($W\equiv1$) is never worse than any pseudo-marginal version.

## Expansion

Write the pseudo-marginal kernel as a Metropolis–Hastings kernel on $\Theta\times[0,\infty)$ with target $\pi(d\theta)Q_\theta(dw)\,w$ and acceptance probability $\min\{1,r(\theta,\theta')w'/w\}$, where $r$ is the exact marginal ratio. Using Strassen's theorem, construct for each $\theta$ a coupling $R_\theta$ of $W^{(1)}\sim Q^{(1)}_\theta$ and $W^{(2)}\sim Q^{(2)}_\theta$ with $E[W^{(2)}\mid W^{(1)}]=W^{(1)}$, and realize both algorithms as kernels $\breve P_1,\breve P_2$ on the common space $\Theta\times(0,\infty)^2$ with a common invariant law, one using the first weight and the other the second. Show that for functions of $\theta$ and the first weight the Dirichlet forms are ordered, $\mathcal{E}_{\breve P_1}\ge\mathcal{E}_{\breve P_2}$ (the order can fail for functions of both weights), by integrating the flow $\min\{w,r\,w'\}$, which is jointly concave in $(w,w')$, against the martingale coupling.

Conclude with the variational formula for the asymptotic variance of a reversible kernel. Write $\mu$ for the common invariant law and $f_0(\theta)=f(\theta)-\pi(f)$. For $\breve P=\breve P_1$ and for $\breve P=\breve P_2$,

$$
v(f,\breve P)=2\sup_{g\in L^2(\mu)}\bigl\{2\langle f_0,g\rangle_\mu-\mathcal{E}_{\breve P}(g)\bigr\}-\|f_0\|_{L^2(\mu)}^2,
$$

where both sides can be $\infty$. For $\breve P_1$, the projection of $g$ onto the functions of $\theta$ and the first weight has the same inner product with $f_0$ and no larger Dirichlet form, since these functions form an invariant subspace of $\breve P_1$ and the kernel is reversible. So for $\breve P_1$ the supremum can be taken over this subspace, and there the ordering of the forms bounds it by the supremum for $\breve P_2$. The asymptotic variances of functions of $\theta$ coincide with those of the original chains.

## Depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Proof depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)
- [Peskun-Tierney ordering of asymptotic variances](peskun-tierney-ordering.md)

## Sources

- C. Andrieu and M. Vihola, *Establishing some order amongst exact approximations of MCMCs*, Annals of Applied Probability 26(5) (2016), 2661–2696, <https://doi.org/10.1214/15-AAP1158>.
