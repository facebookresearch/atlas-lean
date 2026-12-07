# Topological sorting invariance of marginal graph

This page compares the order of the nodes in the true causal graph of a set of phenotypes with the order in its marginal causal graph, whose edges record nonzero total causal effects. It asks whether the two graphs admit the same topological orderings, which a pruning algorithm can use to order its tests.

Let $\mathcal G$ be the true causal DAG over phenotypes $X_1, \dots, X_d$ (with unobserved confounders), and let the marginal causal graph $\mathcal G_M$ have an edge $X_i \to X_j$ whenever $X_i$ has a nonzero total causal effect on $X_j$ (as estimated by pairwise bidirectional Mendelian randomization). A topological ordering of a directed graph is a listing of its nodes in which, for every edge $X_i \to X_j$, the node $X_i$ comes before $X_j$. Write $T_{\mathcal G}$ and $T_{\mathcal G_M}$ for the sets of topological orderings of $\mathcal G$ and of $\mathcal G_M$. Assume the causal Markov condition for $\mathcal G$ (each variable is independent of its non-descendants given its parents in $\mathcal G$) and faithfulness (all independencies in the observed distribution are stable under changes of the parameterization).

**Lemma.** Under these assumptions, $\mathcal G$ and $\mathcal G_M$ have the same topological orderings, that is, $T_{\mathcal G} = T_{\mathcal G_M}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A direct edge implies a nonzero total effect, and a total effect $X_i \to X_j$ requires a directed path, so $\mathcal G_M$ contains the transitive closure of $\mathcal G$; this gives the lemma.

## Sources

- L. Hou, Z. Geng, Z. Yuan, X. Shi, C. Wang, F. Chen, H. Li and F. Xue, "MRSL: a causal network pruning algorithm based on GWAS summary data", Briefings in Bioinformatics 25 (2024) bbae086, <https://doi.org/10.1093/bib/bbae086>, PMCID PMC10940843. Lemma 2.
