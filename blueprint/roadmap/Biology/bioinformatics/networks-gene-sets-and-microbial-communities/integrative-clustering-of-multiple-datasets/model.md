# Multiple Dataset Integration model

The data of an MDI model with `K` datasets and `N`
mixture components per dataset, where dataset `k` has parameter space `Θ k` and measurement
space `X k`:

* a σ-finite reference measure $\nu_k$ on `X k` and a component density $f_k(x \mid \theta)$
  with respect to $\nu_k$, jointly measurable in $(\theta, x)$ and integrating to $1$ in $x$ for
  every $\theta$;
* the prior $G^{(0)}_k$ of the component parameters, a probability measure on `Θ k`;
* the mass parameter $\alpha_k > 0$ of the symmetric Dirichlet prior of the mixture proportions;
* the prior of the association parameters $\Phi = (\varphi_{kl})$, a probability measure on
  $\mathbb{R}^{K \times K}$ under which almost every $\Phi$ has nonnegative entries. Only the
  entries $\varphi_{kl}$ with $k < l$ enter the model.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.3, Eqs. (1)–(3).
