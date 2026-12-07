# MR-separation rules out a direct causal edge

This page asks when an edge of the marginal causal graph of a set of phenotypes, which records total causal effects, is spurious. The test uses multivariable Mendelian randomization on GWAS summary data in place of conditional independence tests.

Let $\mathcal G$ be the true causal DAG over phenotypes $X_1, \dots, X_d$ (with unobserved confounders). Let the marginal causal graph $\mathcal G_M$ have an edge $X_i \to X_j$ whenever $X_i$ has a nonzero total causal effect on $X_j$ (as estimated by pairwise bidirectional Mendelian randomization).

Assume the causal Markov condition for $\mathcal G$: each variable is independent of its non-descendants given its parents in $\mathcal G$. Assume faithfulness for $\mathcal G$: all independencies of the observed distribution are stable and invariant to changes in the parameterization, so that they are exactly the independencies given by [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md) in $\mathcal G$. Also assume that the genetic instruments used in multivariable Mendelian randomization (MVMR) are valid: relevant to at least one exposure, independent of unobserved confounders, and acting on the outcome only through the exposures.

For a set $S$ of other phenotypes, let $\beta_{X_i}$ and $\beta_{X_j}$ be the vectors of associations of the genetic instruments with $X_i$ and with $X_j$. Let $B_S$ be the matrix of their associations with the phenotypes in $S$. All of these come from GWAS summary data. MVMR fits $\beta_{X_j} = \theta_{ij}\,\beta_{X_i} + B_S\,\theta_S + \varepsilon$ by generalized least squares. Here $X_i$ is the exposure, the phenotypes in $S$ are the further exposures, and $X_j$ is the outcome. The coefficient $\theta_{ij}$ is the MVMR direct effect of $X_i$ on $X_j$ adjusting for the genetic associations with $S$, which is the part of the total effect not mediated by $S$. A sufficient separating set for $X_i$ and $X_j$ is a set $S$ of other phenotypes that blocks every mediated path from $X_i$ to $X_j$ and introduces no collider bias.

**Theorem.** Under these assumptions, if, for an edge $X_i \to X_j$ of $\mathcal G_M$, there is a sufficient separating set $S$ such that the MVMR direct effect of $X_i$ on $X_j$ adjusting for the genetic associations with $S$ is zero (written $X_i \perp_{\mathrm{MR}} X_j \mid S$, MR-separation), then $\mathcal G$ has no edge $X_i \to X_j$.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Proof depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Expansion

MVMR regresses the SNP–outcome associations on the SNP–exposure associations of $X_i$ and of the adjustment set, which estimates the direct effect of $X_i$ on $X_j$ not mediated by $S$. Valid instruments make this unconfounded even with latent confounders, which is where MR-separation differs from d-separation. A zero direct effect for a sufficient set that blocks every mediated path and introduces no collider bias rules out a direct edge.

## Sources

- L. Hou, Z. Geng, Z. Yuan, X. Shi, C. Wang, F. Chen, H. Li and F. Xue, "MRSL: a causal network pruning algorithm based on GWAS summary data", Briefings in Bioinformatics 25 (2024) bbae086, <https://doi.org/10.1093/bib/bbae086>, PMCID PMC10940843. Theorem 1.
