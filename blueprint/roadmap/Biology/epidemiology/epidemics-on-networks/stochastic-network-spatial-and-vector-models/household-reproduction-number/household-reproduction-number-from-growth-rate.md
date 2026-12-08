# Household reproduction number from growth rate

This page concerns a household model of an emerging epidemic that grows or declines exponentially. It asks how the household reproduction number, and the number of people each case infects outside its household, can be estimated from the exponential growth rate and the individual generation-time density.

**Setting.** In the household model with Reed–Frost within-household chains and size-biased household sizes, let $\mu_i$ be the expected number of cases in generation $i$ of a typical infected household ($\mu_1 = 1$, $\mu = \sum_i \mu_i$). Each infected individual infects on average $R_G$ people outside its household, with between-household infectiousness $\beta_G(\tau) = R_G\, w(\tau)$. Here $\tau$ is the time since that individual was infected, and $w$ is the generation-time density (with $\int_0^\infty w = 1$). Within-household generation gaps are also drawn from $w$. Let $w^{[i]}$ denote the $i$-fold convolution power of $w$ ($w^{[0]} = \delta_0$, the unit point mass at time 0). The household reproduction number $R_*$ is the mean number of households infected by one infected household. Let $w_* = \frac{1}{\mu}\sum_i \mu_i\, w^{[i]}$ be the household generation-time density. Incidence grows exponentially at rate $r$ when it has the form $I(t) = I(0)\, e^{rt}$, and $R_*(r)$ and $R_G(r)$ are the values of $R_*$ and $R_G$ that the growth rate $r$ implies.

**Proposition.** If incidence grows exponentially at rate $r$ and $R(r) = 1/\int_0^\infty e^{-r\tau} w(\tau)\, d\tau$ is the individual reproduction number computed ignoring households, then

$$R_*(r) = \frac{\mu}{\sum_i \mu_i\, R(r)^{-i}}, \qquad R_G(r) = \frac{1}{\sum_i \mu_i\, R(r)^{-i}} .$$

Without within-household transmission ($\mu_1 = \mu = 1$) these reduce to $R_* = R_G = R(r)$.

## Depends on

- [Reproductive number from growth rate and generation interval](../../../reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/reproduction-number.md)
- [Reed–Frost chain probabilities in size-biased households](reed-frost-chain-probabilities-in-size-biased-households.md)
- [Case reproduction number as a smoothed instantaneous reproduction number](../../../epidemic-inference-and-testing/epidemic-inference-and-surveillance/case-and-instantaneous-reproduction-numbers/case-reproduction-number-as-a-smoothed-instantaneous-reproduction-number.md)
- [Household reproduction number product formula](household-reproduction-number-product-formula.md)
- [Household generation-time distribution](household-generation-time-distribution.md)

## Proof depends on

- [Euler–Lotka equation for the reproductive number](../../../reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff-reproduction-number.md)

## Expansion

The exponential growth rate is the same for individual and household incidence, so the Euler–Lotka relation applied at the household level gives $R_* = 1/\int e^{-r\tau} w_*(\tau)\, d\tau$. The Laplace transform of a convolution is the product of transforms, so $\int e^{-r\tau} w^{[i]} = R(r)^{-i}$, which yields the result. Ignoring saturation of within-household generation times overestimates $R_*$. Putting all secondary household cases in generation 2 ($\mu_2' = \sum_{i \ge 2}\mu_i$) gives a practical lower bound.

## Sources

- C. Fraser, *Estimating individual and household reproduction numbers in an emerging epidemic*, PLoS ONE (2007). <https://doi.org/10.1371/journal.pone.0000758> (PMCID: PMC1950082). Methods, Equations (36)–(39).
