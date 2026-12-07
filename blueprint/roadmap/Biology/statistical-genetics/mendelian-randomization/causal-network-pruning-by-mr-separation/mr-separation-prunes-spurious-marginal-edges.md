# MR-separation prunes spurious marginal edges

This page asks when a multivariable Mendelian randomization test on GWAS summary data shows that an edge of a marginal causal graph, which records total causal effects between phenotypes, is not a direct edge of the true causal graph. It sets out MR-separation, the criterion used to prune such edges.

Let $\mathcal G$ be the true causal DAG over phenotypes $X_1, \dots, X_d$ (with unobserved confounders), and let the marginal causal graph $\mathcal G_M$ have an edge $X_i \to X_j$ whenever $X_i$ has a nonzero total causal effect on $X_j$ (as estimated by pairwise bidirectional Mendelian randomization). Assume the causal Markov condition for $\mathcal G$ (each variable is independent of its non-descendants given its parents in $\mathcal G$) and faithfulness (all independencies in the observed distribution are stable under changes of the parameterization, so together with d-separation they are exactly those of $\mathcal G$), and that the genetic instruments used in multivariable Mendelian randomization (MVMR) are valid: relevant to at least one exposure, independent of unobserved confounders, and acting on the outcome only through the exposures.

For an edge $X_i \to X_j$ of $\mathcal G_M$ and a set $S$ of other phenotypes, MVMR regresses the SNP–outcome associations $\Gamma_j$ (the genetic associations of the instruments with $X_j$) on the SNP–exposure associations $\gamma_i$ of $X_i$ and $\gamma_k$ of each $X_k$ in $S$, in the model $\Gamma_j = \theta_{ij}\gamma_i + \sum_{X_k \in S}\theta_{kj}\gamma_k + \varepsilon$, fitted by generalized least squares. The coefficient $\theta_{ij}$ is the MVMR direct effect of $X_i$ on $X_j$ adjusting for the genetic associations with $S$, that is, the effect of $X_i$ on $X_j$ not mediated by $S$. A sufficient separating set for $X_i$ and $X_j$ is a set $S$ of observed phenotypes that blocks every mediated path from $X_i$ to $X_j$ and introduces no collider bias, so it contains no collider on which both $X_i$ and $X_j$ have direct edges.

**Theorem.** Under the causal Markov condition, faithfulness and valid instruments, if, for an edge $X_i \to X_j$ of $\mathcal G_M$, there is a sufficient separating set $S$ such that the MVMR direct effect of $X_i$ on $X_j$ adjusting for the genetic associations with $S$ is zero (written $X_i \perp_{\mathrm{MR}} X_j \mid S$, MR-separation), then $\mathcal G$ has no edge $X_i \to X_j$.

Remark. Candidate separating sets are all nodes on open paths from $X_i$ to $X_j$, a minimal sufficient adjustment set together with all mediators, or all other nodes except the colliders of $X_i$ and $X_j$. Testing the edges of $\mathcal G_M$ in topological order and iterating to convergence prunes $\mathcal G_M$ to an estimate of $\mathcal G$ using summary data only. The edges and colliders of $\mathcal G$ are kept in $\mathcal G_M$, and the two graphs have the same topological orderings, as the pages listed under Proof depends on state.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Proof depends on

- [Marginal graph contains true edges and colliders](marginal-graph-contains-true-edges-and-colliders.md)
- [Topological sorting invariance of marginal graph](topological-sorting-invariance-of-marginal-graph.md)

## Expansion

MVMR regresses the SNP–outcome associations on the SNP–exposure associations of $X_i$ and of the adjustment set, which estimates the direct effect of $X_i$ on $X_j$ not mediated by $S$; valid instruments make this unconfounded even with latent confounders, which is where MR-separation differs from d-separation. A zero direct effect for a sufficient set that blocks every mediated path and introduces no collider bias rules out a direct edge.

## Sources

- L. Hou, Z. Geng, Z. Yuan, X. Shi, C. Wang, F. Chen, H. Li and F. Xue, "MRSL: a causal network pruning algorithm based on GWAS summary data", Briefings in Bioinformatics 25 (2024) bbae086, <https://doi.org/10.1093/bib/bbae086>, PMCID PMC10940843. Theorem 1.
