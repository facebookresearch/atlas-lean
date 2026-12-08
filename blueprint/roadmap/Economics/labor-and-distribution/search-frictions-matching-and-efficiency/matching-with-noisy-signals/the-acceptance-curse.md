
# The acceptance curse

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let the women use reservation-signal strategies with thresholds $\hat\omega(x)$, so that $\Lambda_x = [\hat\omega(x), \bar\omega]$, and let $a$, $\gamma$ and $\Psi$ be the men's quantities, with $\Psi(y)$ the value of the man's functional equation. Then:

1. $a(\theta, y)$ is nondecreasing in $y$;
2. if $\hat\omega(x)$ is nondecreasing in $x$, then $\gamma(\theta, y)$ is nondecreasing in $y$, and

    $$\gamma(\theta, y) \le E\Bigl[\frac{x}{1 - \beta} \Bigm| \theta\Bigr] = \int_{\underline x}^{\bar x} \frac{x}{1 - \beta}\, k(x \mid \theta)\, dx;$$

3. if $\hat\omega(x)$ is nondecreasing in $x$, then $\Psi(y)$ is nondecreasing in $y$.

Item 2 is the *acceptance curse*: being accepted lowers a man's estimate of his partner's type.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

- [An integral identity for products of integrals](an-integral-identity-for-products-of-integrals.md): a proof prerequisite, for item 2.
- [Matching equilibria are equilibria of a Bayesian game](matching-equilibria-are-equilibria-of-a-bayesian-game.md): a proof prerequisite, for the formula for $\beta\Psi(y)$ used in item 3.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- item 1:

    $$a(\theta, y) = \int (1 - N(\hat\omega(x) \mid y))\, k(x \mid \theta)\, dx,$$

    and $\partial N(\omega \mid y)/\partial y \le 0$ by the monotone likelihood ratio property of $n$; differentiating under the integral sign gives $a_y \ge 0$ (proof obligation);

- item 2, monotonicity: $\gamma_y = (\rho_y a - \rho a_y)/a^2$ with $\rho = a\gamma$; the identity applied with $f(x) = x/(1 - \beta)$,

    $$g(x) = -\partial N(\hat\omega(x) \mid y)/\partial y\; k(x \mid \theta),$$

    $z = 1$ and $h(x) = (1 - N(\hat\omega(x) \mid y))\, k(x \mid \theta)$ writes $\rho_y a - \rho a_y$ as an integral over $s < t$ whose integrand is nonnegative, because $1 - N(\hat\omega(x) \mid y)$ is log-supermodular in $(x, y)$ when $\hat\omega$ is nondecreasing (proof obligation);

- item 2, the bound:

    $$E[x/(1 - \beta) \mid \theta] - \gamma(\theta, y) = \int \frac{x}{1 - \beta} H(x \mid y)\, k(x \mid \theta)\, dx$$

    with

    $$H(x \mid y) = 1 - (1 - N(\hat\omega(x) \mid y))/\int (1 - N(\hat\omega(t) \mid y))\, k(t \mid \theta)\, dt;$$

    since $\int H k = 0$ and $H$ changes sign at most once, from negative to positive, the integral of the increasing function $x/(1 - \beta)$ against $H k$ is nonnegative (proof obligation);

- item 3: differentiating $\beta\Psi(y)$ at the optimal threshold, with $\gamma(\hat\theta(y), y) = \beta\Psi(y)$ at an interior threshold, shows $\Psi_y \ge 0$ if

    $$\int_{\hat\theta}^{\bar\theta} a_y (\gamma - \gamma(\hat\theta, y))\, m\, d\theta + \int_{\hat\theta}^{\bar\theta} a\, \gamma_y\, m\, d\theta \ge 0,$$

    which follows from items 1 and 2 and the monotonicity of $\gamma$ in $\theta$ (proof obligation).

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.3, Proposition 4 (p. 97), and its proof in the Appendix (pp. 111–112), which uses Lemma 1 and, for the bound in item 2, a lemma of Persico (2000, Lemma 1) whose argument is written out above.
