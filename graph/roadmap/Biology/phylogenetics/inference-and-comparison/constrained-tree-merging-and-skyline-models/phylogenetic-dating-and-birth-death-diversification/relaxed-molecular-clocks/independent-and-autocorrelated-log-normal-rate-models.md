# Independent and autocorrelated log-normal rate models

**Setting.** A rooted time tree has node ages $t_v$ and branches $b$ with time durations $\Delta t_b$. A relaxed molecular clock assigns a substitution rate $r_b > 0$ to every branch, so that the expected number of substitutions per site on $b$ is $d_b = r_b \Delta t_b$. Let $\mu > 0$ be the mean rate (for one locus) and $\sigma^2 > 0$ a dispersion parameter.

**Independent rates (IR).** The branch rates are i.i.d. log-normal with mean $\mu$:

$$\log r_b \sim \mathcal{N}\big(\log\mu - \tfrac{1}{2}\sigma^2,\ \sigma^2\big), \qquad \mathbb{E}[r_b] = \mu,\ \ \mathrm{Var}(\log r_b) = \sigma^2 .$$

**Autocorrelated rates (AR, geometric Brownian motion).** The root rate is $\mu$, and the rate at a node $v$ with parent $u$ is drawn given the parent's rate as

$$\log r_v \mid r_u \sim \mathcal{N}\big(\log r_u - \tfrac{1}{2}\sigma^2 \Delta t_{uv},\ \sigma^2 \Delta t_{uv}\big),$$

where $\Delta t_{uv} = t_u - t_v$, and the rate for a branch is "the rate at the midpoint of a branch" (Rannala and Yang, Theory, before Equation (3)).

**Proposition.**

1. Under AR, $\mathbb{E}[r_v \mid r_u] = r_u$, and the rates along any root-to-tip path form a mean-preserving geometric Brownian motion: $\mathrm{Var}(\log r_v - \log r_u) = \sigma^2 \Delta t_{uv}$.
2. Under AR, two sister lineages that split at age $t$ have $\mathrm{Var}(\log r_1 - \log r_2 \mid \text{split rate}) = 2\sigma^2 t$, which tends to $0$ as $t \to 0$; under IR the corresponding variance is $2\sigma^2$ at every time scale.
3. Under both models only the products $d_b = r_b \Delta t_b$ enter the sequence likelihood, so rates and times are not separately identifiable without a prior on times (fossil calibrations).

## Remarks

**The source's version.**

Rannala and Yang, Systematic Biology 56 (2007), Abstract: "The prior for lineage-specific substitution rates is specified using either a model with autocorrelated rates among adjacent lineages (based on a geometric Brownian motion model of rate drift) or a model with independent rates among lineages specified by a log-normal probability distribution."

Rannala and Yang, Systematic Biology 56 (2007), Theory, "The Bayesian Framework": "The logarithm of the rate drifts according to a Brownian motion process and the rate evolves according to a geometric Brownian motion process. Thus, given the rate … in the ancestor, the rate $r$ time $t$ later has a lognormal distribution. Kishino et al. (2001) force the expectation of the rate $r$ to equal the ancestral rate …, that is …, by applying a bias-correction term" (formulas elided; stated below): the ancestral rate $r_A$ and $E(r \mid r_A) = r_A$.

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (2): "Similarly, let …, …, and then …" (formulas elided; stated below): $y = \log(r)$, $y_A = \log(r_A)$ and $y \mid y_A \sim N(y_A - t\sigma^2/2,\ t\sigma^2)$.

Rannala and Yang, Systematic Biology 56 (2007), Theory, before Equation (3): "We refer to the rate at the midpoint of a branch as the rate for the branch; this is used to approximate the average rate for the whole branch."

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (7): "For the root, the rates of its two daughter branches, given the rate at the root ($\mu$), have independent lognormal distributions." and "Because the autocorrelation model assumes that the geometric Brownian motion process is homogeneous, $\mu$ is also the mean rate across the tree."

Rannala and Yang, Systematic Biology 56 (2007), Theory, before and after Equation (9): "The average rate over the $i$th branch is given by the log-normal density" and "Parameter $\mu$ is the mean of the rate for all lineages and … is the variance of the log rate" (symbol elided: $\sigma^2$).

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (9): "However, parameter … does not have the same interpretation; under the autocorrelated rates model, the variance of the rate for a descendant branch given the rate for an ancestral branch depends on the elapsed time $t$, but under the independent rates model, the variance depends on … only" (symbol elided: $\sigma^2$).

Rannala and Yang, Systematic Biology 56 (2007), "Bayesian Inference with Infinite Number of Sites": "In the limit as the number of sites tends to infinity, the likelihood becomes a point mass with density concentrated at the true values of the branch lengths."

dos Reis et al., Systematic Biology (2018), Methods, "Effect of Genome-Scale Data": "In divergence time estimation, which is an unconventional estimation problem, the nonidentifiability of times and rates means that the uncertainty in the posterior of times does not converge to zero as the amount of molecular data (the sample size) approaches infinity, but rather converge to a limiting value imposed by the uncertainties in the fossil calibrations (Yang and Rannala 2006; Rannala and Yang 2007)."

## Sources

- M. dos Reis, G. F. Gunnell, J. Barba-Montoya, A. Wilkins, Z. Yang and A. D. Yoder, *Using phylogenomic data to explore the effects of relaxed clocks and calibration strategies on divergence time estimation: primates as a test case*, Systematic Biology (2018). <https://doi.org/10.1093/sysbio/syy001> (PMCID: PMC6005039). Methods: "Rate Prior", "MCMC and Bayesian Selection of Clock Model", "Effect of Genome-Scale Data"; Results: "Effect of Genome-Scale Data" (Figure 6); Discussion: "Clock Model".
- B. Rannala and Z. Yang, *Inferring speciation times under an episodic molecular clock*, Systematic Biology 56(3) (2007), 453–466, <https://doi.org/10.1080/10635150701420643>; author copy <https://www.rannala.org/reprints/2007/Rannala2007.pdf>. Abstract; Theory, "The Bayesian Framework" and Equations (2)–(9); "Bayesian Inference with Infinite Number of Sites".
