# Bad local maxima of the Gaussian mixture likelihood

For every $M\ge3$ there are well-separated uniform mixtures of $M$ spherical Gaussians whose population likelihood has arbitrarily bad local maxima, and on which randomly initialized EM fails with probability $1-e^{-\Omega(M)}$.

**Theorem (Jin–Zhang–Balakrishnan–Wainwright–Jordan).** For $M\ge3$ and $\mu^*=(\mu_1^*,\dots,\mu_M^*)$ in $\mathbb R^d$ let $\mathrm{GMM}(\mu^*)=\frac1M\sum_{i=1}^MN(\mu_i^*,I_d)$, call it $\xi$-separated if $\|\mu_i^*-\mu_j^*\|\ge\xi$ for all $i\ne j$ and well-separated if this holds with $\xi=\Omega(\sqrt d)$, and let

$$
L(\mu)=\mathbb E_{X\sim\mathrm{GMM}(\mu^*)}\log\Big(\frac1M\sum_{i=1}^M\phi(X-\mu_i)\Big)
$$

be the population log-likelihood, $\phi$ the standard normal density. "Random initialization" means drawing $\mu_1^0,\dots,\mu_M^0$ i.i.d. from $\mathrm{GMM}(\mu^*)$ (the population version of initializing at uniformly random data points).

1. (landscape) For every $M\ge3$ and $C_{\mathrm{gap}}>0$ there are a well-separated $\mathrm{GMM}(\mu^*)$ (in dimension $d=1$) and a local maximum $\mu'$ of $L$ with $L(\mu')\le L(\mu^*)-C_{\mathrm{gap}}$.
2. (EM failure) There is a universal $c>0$ such that for every $M\ge3$ and $C_{\mathrm{gap}}>0$ there is a well-separated $\mathrm{GMM}(\mu^*)$ for which population EM from random initialization satisfies $\mathbb P\big(\forall t\ge0:\ L(\mu^t)\le L(\mu^*)-C_{\mathrm{gap}}\big)\ge1-e^{-cM}$; the same holds for first-order EM with any constant step size $s\in(0,1)$.
3. (no strict saddles) For any $M$-component spherical mixture, first-order EM with constant step size $s\in(0,1)$ and random initialization converges to a critical point of $L$, and converges to any given strict saddle point with probability $0$.

Parts 1–2 are existence statements about specific configurations, not claims about every mixture.

## Expansion

For part 1, place true centers in two groups very far apart and construct a configuration with too many estimated centers in one group and too few in the other; show by explicit Taylor and tail estimates that it is a local maximum whose value is lower by an amount growing with the separation. For part 2, show that with this hierarchical configuration EM never moves a center between groups, and repeat the construction inside the groups. A single split into two groups would receive the right numbers of centers with probability of order $M^{-1/2}$; only all the nested traps together bring this probability down to $e^{-\Omega(M)}$. For part 3, note that first-order EM is gradient ascent with a step size for which the update is a local diffeomorphism, and apply the stable manifold theorem to an initialization law with a density, which excludes each given strict saddle point; convergence to a critical point needs a separate argument.

## Depends on

- [Each EM step for the Bernoulli mixture does not decrease the log-likelihood](../../bayesian-inference-and-sampling/mixture-models/log-lik-le-em-step.md)

## Proof depends on

- [Each EM step for the Bernoulli mixture does not decrease the log-likelihood](../../bayesian-inference-and-sampling/mixture-models/log-lik-le-em-step.md)

## Sources

- C. Jin, Y. Zhang, S. Balakrishnan, M. J. Wainwright and M. I. Jordan, *Local maxima in the likelihood of Gaussian mixture models: structural results and algorithmic consequences*, Advances in Neural Information Processing Systems 29 (2016), Theorems 1–4. [https://proceedings.neurips.cc/paper_files/paper/2016/hash/3875115bacc48cca24ac51ee4b0e7975-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2016/hash/3875115bacc48cca24ac51ee4b0e7975-Abstract.html)
