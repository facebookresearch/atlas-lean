# Natural-gradient stochastic variational inference equals coordinate ascent in expectation

In conditionally conjugate exponential-family models, the natural gradient of the evidence lower bound in the global variational parameter equals the coordinate-ascent update minus the current parameter, so noisy natural gradients give stochastic variational inference.

**Theorem (Hoffman–Blei–Wang–Paisley).** Let global parameters $\beta$ have prior $p(\beta)\propto h(\beta)\exp(\eta_g\cdot t(\beta)-a_g(\eta_g))$ in a minimal exponential family and, given $\beta$, let $(x_i,z_i)$, $i\le N$, be independent with complete conditionals in exponential families conjugate to it, so that $p(\beta\mid x,z)$ has natural parameter $\eta_g+\sum_{i\le N}\tilde t(x_i,z_i)$. Use the mean-field family $q(\beta\mid\lambda)\prod_iq(z_i\mid\phi_i)$ with $q(\beta\mid\lambda)$ in the prior's family, whose Fisher information $\nabla^2a_g(\lambda)$ is positive definite by minimality. Then the natural gradient of the evidence lower bound $\mathcal{L}(\lambda,\phi)$ in $\lambda$, namely $(\nabla^2a_g(\lambda))^{-1}\nabla_\lambda\mathcal{L}$, equals

$$
\hat\nabla_\lambda\mathcal{L}=\eta_g+\sum_{i=1}^NE_{\phi_i}\bigl[\tilde t(x_i,z_i)\bigr]-\lambda ,
$$

so a unit natural-gradient step is the coordinate-ascent update for $\lambda$. For $I$ uniform on $\{1,\dots,N\}$ and fixed local factors $\phi$, $\eta_g+N\,E_{\phi_I}[\tilde t(x_I,z_I)]-\lambda$ is an unbiased estimate of $\hat\nabla_\lambda\mathcal{L}(\lambda,\phi)$. If moreover each $\phi\mapsto\mathcal{L}(\lambda,\phi)$ has a unique maximizer $\phi^*(\lambda)$ depending differentiably on $\lambda$, then $\mathcal{L}^*(\lambda)=\max_\phi\mathcal{L}(\lambda,\phi)$ is differentiable with $\nabla\mathcal{L}^*(\lambda)=\nabla_\lambda\mathcal{L}(\lambda,\phi^*(\lambda))$ by the envelope identity, so the same estimate with $\phi=\phi^*(\lambda)$ is unbiased for the natural gradient of $\mathcal{L}^*$.

With step sizes $\rho_t>0$, $\sum_t\rho_t=\infty$, $\sum_t\rho_t^2<\infty$, the iteration $\lambda_{t+1}=\lambda_t+\rho_t\widehat\nabla_\lambda$ is a stochastic gradient method preconditioned by the inverse Fisher matrix. By the theorem of Bertsekas and Tsitsiklis on gradient methods with errors, if $\mathcal{L}^*$ is bounded above and continuously differentiable on the whole parameter space with Lipschitz gradient, the eigenvalues of $\nabla^2a_g(\lambda_t)$ stay in a fixed compact subset of $(0,\infty)$, and the noise has conditional mean zero and conditional second moment at most $A+B\|\nabla\mathcal{L}^*(\lambda_t)\|^2$, then $\mathcal{L}^*(\lambda_t)$ converges and $\nabla\mathcal{L}^*(\lambda_t)\to0$ almost surely. This is convergence to the set of stationary points, not convergence of $\lambda_t$ to a point or to a local optimum.

## Expansion

Write the evidence lower bound as a function of $\lambda$ for fixed local factors using exponential-family identities, and compute its Euclidean gradient $\nabla^2a_g(\lambda)\bigl(\eta_g+\sum_iE\tilde t-\lambda\bigr)$. Identify the Fisher information of $q(\beta\mid\lambda)$ with $\nabla^2a_g(\lambda)$ and premultiply by its inverse to get the natural gradient. Show unbiasedness of the single-observation estimate after optimizing $\phi_I$, and invoke Robbins–Monro convergence theory for the resulting stochastic iteration.

## Depends on

- [The CAVI update maximizes the ELBO over the first factor](../../mean-field-variational-inference/elbo-le-elbo-cavi.md)
- [The ELBO is the log evidence minus the KL divergence](../../mean-field-variational-inference/elbo-eq-log-evidence-sub-kl.md)

## Proof depends on

- [The CAVI update maximizes the ELBO over the first factor](../../mean-field-variational-inference/elbo-le-elbo-cavi.md)
- [The ELBO is the log evidence minus the KL divergence](../../mean-field-variational-inference/elbo-eq-log-evidence-sub-kl.md)

## Sources

- M. D. Hoffman, D. M. Blei, C. Wang and J. Paisley, *Stochastic variational inference*, Journal of Machine Learning Research 14 (2013), 1303–1347, Sections 2.3–2.4, [https://jmlr.org/papers/v14/hoffman13a.html](https://jmlr.org/papers/v14/hoffman13a.html).
- D. P. Bertsekas and J. N. Tsitsiklis, *Gradient convergence in gradient methods with errors*, SIAM Journal on Optimization 10(3) (2000), 627–642.
