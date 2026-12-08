# Dependence of parents-only Markov blanket nodes

This page looks at a disease status whose Markov blanket holds only its parents, as in a faithful DAG model of SNP genotypes and disease. It asks how each member of that blanket relates to the disease status when we condition on other sets of variables.

Let $V$ be a finite set of discrete variables (SNP genotypes and a disease status $T$) with joint distribution $J$ that is faithful to a directed acyclic graph $G$ on $V$: the conditional independences of $J$ are exactly those implied by d-separation in $G$. For variables $X, Y$ and a set $S \subseteq V$, $X \perp Y \mid S$ means that $X$ and $Y$ are conditionally independent given $S$ under $J$, that is $P(X \mid Y, S) = P(X \mid S)$. $X$ is dependent on $Y$ given $S$ when this fails. A parent of $T$ is a variable with an edge into $T$ in $G$. A child of $T$ is a variable with an edge from $T$. A co-parent of $T$ is another parent of a child of $T$. The Markov blanket $\mathrm{MB}(T)$ is the minimal set with $T \perp X \mid \mathrm{MB}(T)$ for all $X \notin \mathrm{MB}(T) \cup \{T\}$. Under faithfulness it is unique and equals the parents, children and co-parents of $T$.

**Theorem.** If $\mathrm{MB}(T)$ consists only of parents of $T$, every $X \in \mathrm{MB}(T)$ is dependent on $T$ given every subset of $V \setminus \{T, X\}$.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Markov Blanket](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/markov-blanket.md)

## Proof depends on

- [Adjacency criterion in faithful DAG models](adjacency-criterion-in-faithful-dag-models.md)

## Expansion

This follows from the [adjacency criterion in faithful DAG models](adjacency-criterion-in-faithful-dag-models.md) because every parent is adjacent to $T$.

## Sources

- B. Han, X.-W. Chen and Z. Talebizadeh, "FEPI-MB: identifying SNPs-disease association using a Markov Blanket-based approach", BMC Bioinformatics 12 (Suppl. 12) (2011) S3, <https://doi.org/10.1186/1471-2105-12-S12-S3>, PMCID PMC3247084. Theorem 3.
