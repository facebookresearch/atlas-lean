# Marginal causal graph keeps edges and colliders

This page compares the true causal graph of a set of phenotypes with its marginal causal graph, whose edges record nonzero total causal effects. It asks which edges and colliders of the true graph also appear in the marginal graph.

Let $\mathcal G$ be the true causal DAG over phenotypes $X_1, \dots, X_d$ (with unobserved confounders). Let the marginal causal graph $\mathcal G_M$ have an edge $X_i \to X_j$ whenever $X_i$ has a nonzero total causal effect on $X_j$ (as estimated by pairwise bidirectional Mendelian randomization). A collider of a directed graph is a node $X_k$ together with two edges $X_i \to X_k \leftarrow X_j$ that point into it. Assume the causal Markov condition for $\mathcal G$: each variable is independent of its non-descendants given its parents in $\mathcal G$. Also assume faithfulness: all independencies of the observed distribution are stable and invariant to changes in the parameterization.

**Lemma.** Under these assumptions, every edge and every collider of $\mathcal G$ is present in $\mathcal G_M$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A direct edge implies a nonzero total effect, and a total effect $X_i \to X_j$ requires a directed path, so $\mathcal G_M$ contains the transitive closure of $\mathcal G$. This gives the statement.

## Sources

- L. Hou, Z. Geng, Z. Yuan, X. Shi, C. Wang, F. Chen, H. Li and F. Xue, "MRSL: a causal network pruning algorithm based on GWAS summary data", Briefings in Bioinformatics 25 (2024) bbae086, <https://doi.org/10.1093/bib/bbae086>, PMCID PMC10940843. Lemma 1.
