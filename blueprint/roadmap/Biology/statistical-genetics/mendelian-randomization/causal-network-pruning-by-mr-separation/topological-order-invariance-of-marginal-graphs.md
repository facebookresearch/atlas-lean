# Topological order invariance of marginal graphs

This page compares the true causal graph of a set of phenotypes with its marginal causal graph, whose edges record nonzero total causal effects. It asks how the orderings of the phenotypes that respect the edges of the two graphs relate.

Let $\mathcal G$ be the true causal DAG over phenotypes $X_1, \dots, X_d$ (with unobserved confounders). Let the marginal causal graph $\mathcal G_M$ have an edge $X_i \to X_j$ whenever $X_i$ has a nonzero total causal effect on $X_j$ (as estimated by pairwise bidirectional Mendelian randomization). A topological ordering of a directed graph is an ordering of its nodes in which every edge goes from an earlier node to a later node. Assume the causal Markov condition for $\mathcal G$: each variable is independent of its non-descendants given its parents in $\mathcal G$. Also assume faithfulness: all independencies of the observed distribution are stable and invariant to changes in the parameterization.

**Lemma.** Under these assumptions, $\mathcal G$ and $\mathcal G_M$ have the same topological orderings.

## Depends on

None.

## Proof depends on

None.

## Expansion

A direct edge implies a nonzero total effect, and a total effect $X_i \to X_j$ requires a directed path, so $\mathcal G_M$ contains the transitive closure of $\mathcal G$. This gives the statement.

## Sources

- L. Hou, Z. Geng, Z. Yuan, X. Shi, C. Wang, F. Chen, H. Li and F. Xue, "MRSL: a causal network pruning algorithm based on GWAS summary data", Briefings in Bioinformatics 25 (2024) bbae086, <https://doi.org/10.1093/bib/bbae086>, PMCID PMC10940843. Lemma 2.
