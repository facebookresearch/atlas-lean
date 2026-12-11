# Nominal coverage of credible intervals under the prior predictive

Let $\Theta$ be a nonempty standard Borel parameter space and let $D$ be a measurable data space. Let $\mu$ be a probability prior on $\Theta$ and $\kappa$ a Markov likelihood kernel from $\Theta$ to $D$, defining the joint law $\theta \sim \mu$, $d \mid \theta \sim \kappa(\theta)$, with joint measure $\mu \otimes \kappa$. Choose a Markov posterior version $\eta$ equal to Mathlib's posterior $\kappa^\dagger_\mu$ almost everywhere under the data marginal $\kappa \circ \mu$. For $\alpha \in (0,1)$, let $I_\alpha(d)$ be any set-valued map whose coverage event $\{(\theta,d) : \theta \in I_\alpha(d)\}$ is measurable, with posterior credibility exactly $\alpha$,

$$\eta(d)(I_\alpha(d)) = \alpha \quad \text{for every } d,$$

**Proposition.** If $(\theta, d)$ is drawn from the joint generative model, then $\Pr\big(\theta \in I_\alpha(d)\big) = \alpha$. Consequently, for $n$ independent replicates $(\theta_i, d_i)$ on any probability space, each almost everywhere measurable and each having the joint law $\mu \otimes \kappa$, the number of indices with $\theta_i \in I_\alpha(d_i)$ is $\operatorname{Binomial}(n, \alpha)$. For $n = 100$ and $\alpha = 0.95$, the equal-tailed central $95\%$ range of this count is $90$ to $99$, where the endpoints are the smallest natural numbers whose binomial cumulative probabilities reach $0.025$ and $0.975$, respectively.

## Remarks

The source's claims beyond the statement above. Mendes, Bouckaert, Carvalho and Drummond (2025), section "Coverage validation": "Coverage values only have bearing on model correctness if, and only if, random variables are sampled from the same prior distribution used in inference." The same section, after its Scenario 3: "Put simply, obtaining appropriate coverage may not be enough to ascertain that a model is correct." Clade-coverage procedure (the paragraph opening "The second validation strategy we introduce"): "Put differently, one expects that true clades comprise 10% of all clades with posterior support of 0.1, 20% of all clades with posterior support of 0.2, and so on".

The source states the coverage result for highest-posterior-density credible intervals (section "Coverage validation"; symbols as in the source): "Now taking a set of parameter values $\theta_i$ sampled from $f_\Theta(\cdot)$ it can be shown that $\Pr(\theta_i\in I_\alpha(d))=\alpha$, that is, that $100\times\alpha$% HPDs have nominal coverage under the true generative model (a proof for any $\alpha$ is provided in the supplementary material). More formally, the coverage of $n$ intervals obtained as above will be distributed as binomial random variable with $n$ trials and success probability $\alpha$. When $n=100$ and $\alpha=0.95$, the 95%-central interquantile interval for the number of simulations containing the correct data-generating parameter is between $90$ and $99$".

## Sources

- F. K. Mendes, R. Bouckaert, L. M. Carvalho, A. J. Drummond, "How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025) 158–175, coverage-validation section (HPD definition, coverage statement (stated there for credible intervals), Figure 3 and Table 2) and the clade-coverage procedure, <https://doi.org/10.1093/sysbio/syae064>, PMCID PMC11809579.
