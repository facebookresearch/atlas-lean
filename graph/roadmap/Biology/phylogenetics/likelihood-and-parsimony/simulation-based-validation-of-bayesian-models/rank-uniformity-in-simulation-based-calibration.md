# Rank uniformity for tree topologies via distance to a reference tree

In the generative setting of [Nominal coverage of credible intervals under the prior predictive](nominal-coverage-of-credible-intervals-under-the-prior-predictive.md), draw a phylogeny $\theta \sim f_\Theta$, then data $d \sim f_{D\mid\Theta}(\cdot\mid\theta)$, then $L$ trees $\theta'_1, \dots, \theta'_L$ that, given $d$, are independent draws from the exact posterior $f_{\Theta\mid D}(\cdot \mid d)$ and independent of $\theta$. Fix a reference tree $\tau$ on the same taxa, chosen independently of all these draws, and score each tree by its Robinson–Foulds distance $g(\vartheta) = d_{\mathrm{RF}}(\vartheta, \tau)$. Draw independent keys $U_0, \dots, U_L \sim \operatorname{Uniform}(0, 1)$, independent of everything else, and let

$$r = \#\{\, j \le L : (g(\theta'_j), U_j) < (g(\theta), U_0) \,\}$$

in lexicographic order.

**Theorem.** Conditional on $d$ and $\tau$, and hence unconditionally, $r$ is uniformly distributed on $\{0, 1, \dots, L\}$.

## Depends on

- [Nominal coverage of credible intervals under the prior predictive](nominal-coverage-of-credible-intervals-under-the-prior-predictive.md)
- [Randomized rank with independent uniform keys](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/simulation-based-calibration-ranks/randomized-rank.md)
- [Robinson–Foulds distance](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [Conditional uniformity of the randomized rank](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/simulation-based-calibration-ranks/conditional-randomized-rank.md)

## Sources

- F. K. Mendes, R. Bouckaert, L. M. Carvalho, A. J. Drummond, "How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025) 158–175, section on rank-uniformity validation (citing Talts et al. 2018, Theorem 1), Figure 5, and the tree-space extension using the Robinson–Foulds distance, <https://doi.org/10.1093/sysbio/syae064>, PMCID PMC11809579.
- M. Modrák et al., [*Simulation-Based Calibration Checking for Bayesian Computation: The Choice of Test Quantities Shapes Sensitivity*](https://doi.org/10.1214/23-BA1404), *Bayesian Analysis* 20 (2025), §1.2 and §3.1 (random tie breaking for scalar scores).
