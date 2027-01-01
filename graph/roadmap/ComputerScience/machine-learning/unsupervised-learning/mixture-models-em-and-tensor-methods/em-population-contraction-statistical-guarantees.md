# Statistical guarantees for EM via population contraction

Suppose the population EM operator contracts toward the true parameter on a ball of radius $r$ with factor $\kappa<1$. On the event that the sample operator differs from it by at most $\varepsilon_n\le(1-\kappa)r$ uniformly on the ball, sample EM iterates started in the ball converge geometrically to within $\varepsilon_n/(1-\kappa)$ of the truth.

**Theorem (Balakrishnan–Wainwright–Yu).** Let $\theta^*\in\Omega\subseteq\mathbb R^p$ be a fixed point of the population EM operator $M(\theta)=\arg\max_{\theta'\in\Omega}q(\theta'\mid\theta)$, where $q$ is the population surrogate, and let $r>0$ with $\mathbb B_2(r;\theta^*)\subseteq\Omega$. Suppose that:

1. $q(\cdot\mid\theta^*)$ is $\lambda$-strongly concave on $\Omega$ (a convex set containing $\mathbb B_2(r;\theta^*)$ and all M-step outputs $M(\theta)$, $\theta\in\mathbb B_2(r;\theta^*)$), and the gradient stability condition $\|\nabla q(M(\theta)\mid\theta)-\nabla q(M(\theta)\mid\theta^*)\|_2\le\gamma\|\theta-\theta^*\|_2$ holds for all $\theta$ in the ball, with $0\le\gamma<\lambda$; then $M$ contracts toward $\theta^*$ there: $\|M(\theta)-\theta^*\|_2\le\kappa\|\theta-\theta^*\|_2$ with $\kappa=\gamma/\lambda<1$;
2. the sample EM operator $M_n$ satisfies $\sup_{\theta\in\mathbb B_2(r;\theta^*)}\|M_n(\theta)-M(\theta)\|_2\le\varepsilon_n(\delta)$ with probability at least $1-\delta$.

Then, with probability at least $1-\delta$, if $\varepsilon_n(\delta)\le(1-\kappa)r$, for every initialization $\theta^0\in\mathbb B_2(r;\theta^*)$ the sample EM iterates satisfy

$$
\|\theta^t-\theta^*\|_2\le\kappa^t\|\theta^0-\theta^*\|_2+\frac{\varepsilon_n(\delta)}{1-\kappa}\qquad(t\ge0).
$$

The contraction is toward the fixed point $\theta^*$, not a Lipschitz bound between $M(\theta_1)$ and $M(\theta_2)$ for arbitrary pairs. The source applies the theorem separately to symmetric two-component Gaussian mixtures, mixtures of linear regressions and regression with missing covariates, each with its own signal-to-noise condition, ball radius and deviation bound $\varepsilon_n(\delta)$.

## Expansion

Prove the contraction toward $\theta^*$ from strong concavity and gradient stability via the first-order optimality conditions of $M(\theta)$ and $M(\theta^*)=\theta^*$. Combine it with the uniform deviation bound by induction on $t$: $\|\theta^{t+1}-\theta^*\|\le\|M_n(\theta^t)-M(\theta^t)\|+\|M(\theta^t)-\theta^*\|\le\varepsilon_n+\kappa\|\theta^t-\theta^*\|$, keeping iterates inside the ball. For each example, verify gradient stability from the explicit population surrogate and bound the deviation by empirical-process arguments.

## Depends on

- [EM iterates have monotone likelihood](../../bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-iterate-monotone.md)
- [One EM step for the Bernoulli mixture](../../bayesian-inference-and-sampling/mixture-models/em-step.md)

## Proof depends on

- [EM iterates have monotone likelihood](../../bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-iterate-monotone.md)
- [One EM step for the Bernoulli mixture](../../bayesian-inference-and-sampling/mixture-models/em-step.md)

## Sources

- S. Balakrishnan, M. J. Wainwright and B. Yu, *Statistical guarantees for the EM algorithm: from population to sample-based analysis*, Annals of Statistics 45(1) (2017), main theorems and corollaries for the examples. <https://doi.org/10.1214/16-AOS1435>
