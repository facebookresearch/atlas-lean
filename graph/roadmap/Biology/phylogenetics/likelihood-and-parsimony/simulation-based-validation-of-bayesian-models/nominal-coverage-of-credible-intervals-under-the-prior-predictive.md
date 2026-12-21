# Nominal coverage of credible intervals under the prior predictive

Let $\Theta$ be a nonempty standard Borel parameter space and let $D$ be a measurable data space. Let $\mu$ be a probability prior on $\Theta$ and $\kappa$ a Markov likelihood kernel from $\Theta$ to $D$, defining the joint law $\theta \sim \mu$, $d \mid \theta \sim \kappa(\theta)$, with joint measure $\mu \otimes \kappa$. Choose a Markov posterior version $\eta$ equal to Mathlib's posterior $\kappa^\dagger_\mu$ almost everywhere under the data marginal $\kappa \circ \mu$. For $\alpha \in (0,1)$, let $I_\alpha(d)$ be any set-valued map whose coverage event $\{(\theta,d) : \theta \in I_\alpha(d)\}$ is measurable, with posterior credibility exactly $\alpha$,

$$\eta(d)(I_\alpha(d)) = \alpha \quad \text{for every } d,$$

**Proposition.** If $(\theta, d)$ is drawn from the joint generative model, then $\Pr\big(\theta \in I_\alpha(d)\big) = \alpha$. Consequently, for $n$ independent replicates $(\theta_i, d_i)$ on any probability space, each almost everywhere measurable and each having the joint law $\mu \otimes \kappa$, the number of indices with $\theta_i \in I_\alpha(d_i)$ is $\operatorname{Binomial}(n, \alpha)$. For $n = 100$ and $\alpha = 0.95$, the equal-tailed central $95\%$ range of this count is $90$ to $99$, where the endpoints are the smallest natural numbers whose binomial cumulative probabilities reach $0.025$ and $0.975$, respectively.

## Remarks

The source's claims beyond the statement above. Mendes, Bouckaert, Carvalho and Drummond (2025), section "Coverage validation": coverage values say something about whether a model is correct exactly when the random variables come from the very prior distribution that inference uses. The same section, after its Scenario 3: in short, suitable coverage may be insufficient to establish a model's correctness. Clade-coverage procedure (the paragraph opening "The second validation strategy we introduce"): in other words, of the clades whose posterior support is 0.1, one expects 10% to be true clades, of those with support 0.2, 20%, and so forth.

The source states the coverage result for highest-posterior-density credible intervals (section "Coverage validation"; symbols as in the source): for parameter values $\theta_i$ drawn from $f_\Theta(\cdot)$, one can show that $\Pr(\theta_i\in I_\alpha(d))=\alpha$, so that $100\times\alpha$% HPDs attain nominal coverage if the generative model is the true one (the supplement proves it for every $\alpha$); stated more formally, across $n$ intervals built in this way, the coverage follows a binomial distribution with $n$ trials and success probability $\alpha$, and for $n=100$ and $\alpha=0.95$ the central 95% interquantile interval for how many simulations contain the correct data-generating parameter runs from $90$ to $99$.

## Sources

- F. K. Mendes, R. Bouckaert, L. M. Carvalho, A. J. Drummond, "How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025) 158–175, coverage-validation section (HPD definition, coverage statement (stated there for credible intervals), Figure 3 and Table 2) and the clade-coverage procedure, <https://doi.org/10.1093/sysbio/syae064>, PMCID PMC11809579.
