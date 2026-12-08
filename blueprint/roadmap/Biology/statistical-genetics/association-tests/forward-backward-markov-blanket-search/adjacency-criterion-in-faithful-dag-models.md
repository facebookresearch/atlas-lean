# Adjacency criterion in faithful DAG models

This page answers one question about a distribution that is faithful to a directed acyclic graph. The question is how to tell from conditional independences alone which pairs of variables an edge joins. The variables are SNP genotypes and a disease status.

Let $V$ be a finite set of discrete variables (SNP genotypes and a disease status $T$) with joint distribution $J$ that is faithful to a directed acyclic graph $G$ on $V$: the conditional independences of $J$ are exactly those implied by d-separation in $G$. For variables $X, Y$ and a set $S \subseteq V$, $X \perp Y \mid S$ means that $X$ and $Y$ are conditionally independent given $S$ under $J$, that is $P(X \mid Y, S) = P(X \mid S)$. $X$ and $Y$ are dependent given $S$ when this fails. $X$ and $Y$ are adjacent in $G$ when $G$ has an edge between them, in either direction.

**Theorem.** For distinct $X, Y \in V$: $X$ and $Y$ are adjacent in $G$ iff they are dependent given every subset of $V \setminus \{X, Y\}$.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Proof depends on

None.

## Expansion

This is the standard characterization of adjacency in faithful DAG models.

## Sources

- B. Han, X.-W. Chen and Z. Talebizadeh, "FEPI-MB: identifying SNPs-disease association using a Markov Blanket-based approach", BMC Bioinformatics 12 (Suppl. 12) (2011) S3, <https://doi.org/10.1186/1471-2105-12-S12-S3>, PMCID PMC3247084. Theorem 1(1).
