# Nominal coverage of credible intervals under the prior predictive

Let $\Theta$ be a nonempty standard Borel parameter space and let $D$ be a measurable data space. Let $\mu$ be a probability prior on $\Theta$ and $\kappa$ a Markov likelihood kernel from $\Theta$ to $D$, defining the joint law $\theta \sim \mu$, $d \mid \theta \sim \kappa(\theta)$, with joint measure $\mu \otimes \kappa$. Choose a Markov posterior version $\eta$ equal to Mathlib's posterior $\kappa^\dagger_\mu$ almost everywhere under the data marginal $\kappa \circ \mu$. For $\alpha \in (0,1)$, let $I_\alpha(d)$ be any set-valued map whose coverage event $\{(\theta,d) : \theta \in I_\alpha(d)\}$ is measurable, with posterior credibility exactly $\alpha$,

$$\eta(d)(I_\alpha(d)) = \alpha \quad \text{for every } d,$$

**Proposition.** If $(\theta, d)$ is drawn from the joint generative model, then $\Pr\big(\theta \in I_\alpha(d)\big) = \alpha$. Consequently, for $n$ independent replicates $(\theta_i, d_i)$ on any probability space, each almost everywhere measurable and each having the joint law $\mu \otimes \kappa$, the number of indices with $\theta_i \in I_\alpha(d_i)$ is $\operatorname{Binomial}(n, \alpha)$. For $n = 100$ and $\alpha = 0.95$, the equal-tailed central $95\%$ range of this count is $90$ to $99$, where the endpoints are the smallest natural numbers whose binomial cumulative probabilities reach $0.025$ and $0.975$, respectively.

## Expansion

By the tower property, $\Pr(\theta \in I_\alpha(d)) = \mathbb{E}_d\big[\Pr(\theta \in I_\alpha(d) \mid d)\big] = \mathbb{E}_d[\alpha] = \alpha$, because conditionally on $d$ the generating $\theta$ is distributed according to the exact posterior. Independence across replicates gives the binomial law. In practice $I_\alpha(d_i)$ is estimated from $L$ MCMC samples, so the test also detects sampler errors. Coverage within the binomial bounds is necessary but not sufficient for correctness: mild misspecification (e.g. rejection sampling of simulated trees by taxon count) can pass coverage when a parameter's posterior location responds weakly to the data, whereas rank-based checks may still flag it. For tree topologies, the analogous property is that among all clades sampled with posterior support near $q$, a fraction about $q$ are true clades.

## Sources

- F. K. Mendes, R. Bouckaert, L. M. Carvalho, A. J. Drummond, "How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025) 158–175, coverage-validation section (HPD definition, coverage statement, Figure 3 and Table 2) and the clade-coverage procedure, <https://doi.org/10.1093/sysbio/syae064>, PMCID PMC11809579.
