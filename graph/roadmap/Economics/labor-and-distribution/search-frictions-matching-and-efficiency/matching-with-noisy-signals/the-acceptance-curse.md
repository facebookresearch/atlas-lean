
# The acceptance curse

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let the women follow a reservation-signal profile with thresholds $\hat\omega$, each threshold $\hat\omega(x)$ lying in $[\underline\omega, \bar\omega]$: a woman of type $x$ accepts a man exactly when the signal $\omega$ she observes about him satisfies $\omega \ge \hat\omega(x)$, so that her acceptance set is $\Lambda_x = [\hat\omega(x), \bar\omega]$. For a man of type $y$ who observes the signal $\theta$ about the woman he meets, let $a(\theta, y)$ be the probability that she accepts him and $\gamma(\theta, y)$ his expected payoff of marriage given that she accepts (zero when $a(\theta, y) = 0$); let $k(x \mid \theta)$ be the posterior density of her type, $m(\theta)$ the marginal density of the signal and $\beta$ the discount factor. Then, for every signal $\theta \in [\underline\theta, \bar\theta]$, with types $y$ ranging over $[\underline y, \bar y]$:

1. $a(\theta, y)$ is nondecreasing in $y$;
2. if $\hat\omega(x)$ is nondecreasing in $x$, then $\gamma(\theta, y)$ is nondecreasing in $y$, and

    $$\gamma(\theta, y) \le E\Bigl[\frac{x}{1 - \beta} \Bigm| \theta\Bigr] = \int_{\underline x}^{\bar x} \frac{x}{1 - \beta}\, k(x \mid \theta)\, dx;$$

3. if $\hat\omega(x)$ is nondecreasing in $x$, then for all functions $v$ and $\Psi$ that satisfy the man's functional equation

    $$v(\theta, y) = \max\{a(\theta, y)\, \gamma(\theta, y) + (1 - a(\theta, y))\, \beta\, \Psi(y),\ \beta\, \Psi(y)\}, \qquad \Psi(y) = \int_{\underline\theta}^{\bar\theta} v(\theta, y)\, m(\theta)\, d\theta$$

    for all signals $\theta$ and types $y$, with $\theta \mapsto v(\theta, y)\, m(\theta)$ integrable for each $y$, $\Psi(y)$ is nondecreasing in $y$.

Item 2 is the *acceptance curse*: being accepted never raises a man's estimate of his partner's type.

## Remarks

**The source's claims beyond the statement above.** The statement as this page gave it before it was linked, crediting H. Chade's Proposition 4 (Section 3.3, p. 97) as the source item below does:

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let the women use reservation-signal strategies with thresholds $\hat\omega(x)$, so that $\Lambda_x = [\hat\omega(x), \bar\omega]$, and let $a$, $\gamma$ and $\Psi$ be the men's quantities, with $\Psi(y)$ the value of the man's functional equation. Then:

1. $a(\theta, y)$ is nondecreasing in $y$;
2. if $\hat\omega(x)$ is nondecreasing in $x$, then $\gamma(\theta, y)$ is nondecreasing in $y$, and

    $$\gamma(\theta, y) \le E\Bigl[\frac{x}{1 - \beta} \Bigm| \theta\Bigr] = \int_{\underline x}^{\bar x} \frac{x}{1 - \beta}\, k(x \mid \theta)\, dx;$$

3. if $\hat\omega(x)$ is nondecreasing in $x$, then $\Psi(y)$ is nondecreasing in $y$.

Item 2 is the *acceptance curse*: being accepted lowers a man's estimate of his partner's type.

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.3, Proposition 4 (p. 97), and its proof in the Appendix (pp. 111–112), which uses Lemma 1 and, for the bound in item 2, a lemma of Persico (2000, Lemma 1) whose argument is written out above. (not read; unverified) (The argument referred to is now the linked declaration's proof.)
