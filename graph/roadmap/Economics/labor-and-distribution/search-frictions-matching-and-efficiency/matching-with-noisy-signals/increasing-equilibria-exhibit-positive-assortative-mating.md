
# Increasing equilibria exhibit positive assortative mating

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let $(\hat\theta^*(y), \hat\omega^*(x))$ be a nontrivial matching equilibrium in reservation-signal strategies in which $\hat\theta^*$ and $\hat\omega^*$ are nondecreasing. For a man of type $y$, the probability of marriage in a meeting is

$$\int_{\hat\theta^*(y)}^{\bar\theta} a(\theta, y)\, m(\theta)\, d\theta = \int_{\underline x}^{\bar x} \bigl(1 - N(\hat\omega^*(x) \mid y)\bigr) \bigl(1 - M(\hat\theta^*(y) \mid x)\bigr) f(x)\, dx,$$

and whenever it is positive the types of his spouse have the density

$$\pi^*(x \mid y) = \frac{(1 - N(\hat\omega^*(x) \mid y)) (1 - M(\hat\theta^*(y) \mid x)) f(x)}{\int_{\underline x}^{\bar x} (1 - N(\hat\omega^*(t) \mid y)) (1 - M(\hat\theta^*(y) \mid t)) f(t)\, dt}$$

with distribution function $\Pi^*(x \mid y)$. Then the equilibrium exhibits *positive assortative mating*: if $y' > y''$, then $\Pi^*(\cdot \mid y')$ dominates $\Pi^*(\cdot \mid y'')$ in the sense of first-order stochastic dominance, that is, $\Pi^*(x \mid y') \le \Pi^*(x \mid y'')$ for every $x$; and the same holds for women.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the formula for the marriage probability, from the definition of $a$ and Fubini's theorem (proof obligation);
- when the thresholds are nondecreasing, $1 - N(\hat\omega^*(x) \mid y)$ and $1 - M(\hat\theta^*(y) \mid x)$ are log-supermodular in $(x, y)$, by the monotone likelihood ratio property of $n$ and $m$, so $\pi^*(x \mid y)$ has a monotone likelihood ratio in $(x, y)$ (proof obligation);
- a family of densities with a monotone likelihood ratio is ordered by first-order stochastic dominance (proof obligation).

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.3, Theorem 2 and its proof (p. 97). The source states the likelihood ratio property of $\pi^*$ as strict.
