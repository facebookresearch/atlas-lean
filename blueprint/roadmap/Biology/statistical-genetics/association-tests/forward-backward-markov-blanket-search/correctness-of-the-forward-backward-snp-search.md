# Correctness of the forward–backward SNP search

This page looks at a forward–backward Markov blanket search for disease SNPs in a faithful DAG model of SNP genotypes and disease status. It asks what set the search returns when every conditional-independence test is correct.

Let $V$ be a finite set of discrete variables (SNP genotypes and a disease status $T$) with joint distribution $J$ that is faithful to a directed acyclic graph $G$ on $V$: the conditional independences of $J$ are exactly those implied by d-separation in $G$. For variables $X, Y$ and a set $S \subseteq V$, $X \perp Y \mid S$ means that $X$ and $Y$ are conditionally independent given $S$ under $J$, that is $P(X \mid Y, S) = P(X \mid S)$. $X$ is dependent on $Y$ given $S$ when this fails. A parent of $T$ is a variable with an edge into $T$ in $G$. A child of $T$ is a variable with an edge from $T$. A co-parent of $T$ is another parent of a child of $T$. The Markov blanket $\mathrm{MB}(T)$ is the minimal set with $T \perp X \mid \mathrm{MB}(T)$ for all $X \notin \mathrm{MB}(T) \cup \{T\}$. Under faithfulness it is unique and equals the parents, children and co-parents of $T$. $\widehat{\mathrm{MB}}$ denotes the candidate set that the search builds.

**Theorem.** Consider the search that, in a forward phase, repeatedly adds to a candidate set $\widehat{\mathrm{MB}}$ the variable most dependent on $T$ given $\widehat{\mathrm{MB}}$ until no remaining variable is dependent on $T$ given $\widehat{\mathrm{MB}}$, and in a backward phase removes every $X \in \widehat{\mathrm{MB}}$ that is independent of $T$ given some subset of $\widehat{\mathrm{MB}} \setminus \{X\}$. If every conditional-independence test returns the correct answer and disease status has no children in $G$ (so that $\mathrm{MB}(T)$ is the set of parents of $T$), the search returns exactly the parents of $T$.

## Depends on

- [d-separation](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Markov Blanket](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/markov-blanket.md)

## Proof depends on

- [The Markov blanket d-separates a node from all other nodes](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/d-separated-markov-blanket.md)
- [Dependence of parents-only Markov blanket nodes](dependence-of-parents-only-markov-blanket-nodes.md)
- [Markov blanket supersets shield the target](markov-blanket-supersets-shield-the-target.md)

## Expansion

The forward phase stops only when the candidate set shields $T$ from everything outside it, so it contains $\mathrm{MB}(T)$. By [Dependence of parents-only Markov blanket nodes](dependence-of-parents-only-markov-blanket-nodes.md), no true parent can be removed in the backward phase. By [Markov blanket supersets shield the target](markov-blanket-supersets-shield-the-target.md), every false positive becomes independent of $T$ given a subset containing $\mathrm{MB}(T)$, so it is removed. In practice the independence tests are $G^2$ likelihood-ratio tests on genotype contingency tables, and the search detects SNPs that act on disease only jointly (epistasis).

## Sources

- B. Han, X.-W. Chen and Z. Talebizadeh, "FEPI-MB: identifying SNPs-disease association using a Markov Blanket-based approach", BMC Bioinformatics 12 (Suppl. 12) (2011) S3, <https://doi.org/10.1186/1471-2105-12-S12-S3>, PMCID PMC3247084. Theorem 5.
