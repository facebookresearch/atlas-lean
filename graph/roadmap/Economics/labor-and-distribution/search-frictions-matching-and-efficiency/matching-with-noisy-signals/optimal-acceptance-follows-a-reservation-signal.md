
# Optimal acceptance follows a reservation signal

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let the women follow a stationary strategy profile $\sigma_x$. For a man of type $y$ who observes the signal $\theta$ about the woman he meets, let $a(\theta, y)$ be the probability that she accepts him, $\gamma(\theta, y)$ his expected payoff of marriage given that she accepts (zero when $a(\theta, y) = 0$), $m(\theta)$ the marginal density of the signal and $\beta$ the discount factor. Then:

1. there is a unique nonnegative bounded function $v$ on $[\underline\theta, \bar\theta] \times [\underline y, \bar y]$ that satisfies the man's functional equation

    $$v(\theta, y) = \max\bigl\{a(\theta, y)\, \gamma(\theta, y) + (1 - a(\theta, y))\, \beta\, E[v(\cdot, y)],\ \beta\, E[v(\cdot, y)]\bigr\}, \qquad E[v(\cdot, y)] = \int_{\underline\theta}^{\bar\theta} v(\theta, y)\, m(\theta)\, d\theta,$$

    with $\theta \mapsto v(\theta, y)\, m(\theta)$ integrable for each $y$;
2. if the set of women's types $x$ for which $\Lambda_x = \{r : \sigma_x(r) = \mathrm{accept}\}$, restricted to their signal interval, has positive Lebesgue measure itself has positive Lebesgue measure, then for every type $y$ there is a threshold $\hat\theta(y) \in [\underline\theta, \bar\theta)$ such that every stationary profile for the man that accepts exactly the in-domain signals $\theta \ge \hat\theta(y)$ induces an admissible policy whose expected discounted utility is at least that of every admissible policy. A policy maps the man's private history of signals and independent uniform draws to accepting or rejecting, and it is admissible when it is measurable in the history.

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.1, Proposition 1 and its proof (pp. 87–88). The source states the hypothesis of item 2 as nonemptiness of $\Lambda_x$; this page requires positive Lebesgue measure.
