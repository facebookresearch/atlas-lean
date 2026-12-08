# Markov blanket supersets shield the target

This page asks what happens to a variable outside the Markov blanket of a disease status. We condition on the blanket or on a larger set of variables. The setting is a faithful DAG model of SNP genotypes and disease.

Let $V$ be a finite set of discrete variables (SNP genotypes and a disease status $T$) with joint distribution $J$ that is faithful to a directed acyclic graph $G$ on $V$: the conditional independences of $J$ are exactly those implied by d-separation in $G$. For variables $X, Y$ and a set $S \subseteq V$, $X \perp Y \mid S$ means that $X$ and $Y$ are conditionally independent given $S$ under $J$, that is $P(X \mid Y, S) = P(X \mid S)$. The Markov blanket $\mathrm{MB}(T)$ is the minimal set with $T \perp X \mid \mathrm{MB}(T)$ for all $X \notin \mathrm{MB}(T) \cup \{T\}$. Under faithfulness it is unique and equals the parents, children and co-parents of $T$. Below, $X$ is a variable of $V$ other than $T$, and $S$ is a set of variables of $V$ that does not contain $T$.

**Theorem.** If $X \notin \mathrm{MB}(T)$, then $T \perp X \mid S$ for every $S \supseteq \mathrm{MB}(T)$ with $X \notin S$.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Markov Blanket](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/markov-blanket.md)

## Proof depends on

- [The Markov blanket d-separates a node from all other nodes](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/d-separated-markov-blanket.md)

## Expansion

This is the weak-union property applied to $T \perp X \mid \mathrm{MB}(T)$.

## Sources

- B. Han, X.-W. Chen and Z. Talebizadeh, "FEPI-MB: identifying SNPs-disease association using a Markov Blanket-based approach", BMC Bioinformatics 12 (Suppl. 12) (2011) S3, <https://doi.org/10.1186/1471-2105-12-S12-S3>, PMCID PMC3247084. Theorem 4.
