# Lethal-mutagenesis criterion for extinction

This page asks when raising the probability of deleterious effects during replication, as mutagenic drugs do, suffices to drive a viral population to extinction in the simple phenotypic branching model, and how that condition involves both mutation and the maximal replication capacity.

**Model.** Viral particles are classified by their replication capacity $r \in \{0,1,\dots,R\}$, where $R$ is the maximal capacity. In each generation a particle of class $r$ produces exactly $r$ progeny. Independently, each copy suffers a deleterious effect with probability $d \in (0,1]$, becoming class $r-1$, or a neutral effect with probability $c = 1 - d$, staying in class $r$. Beneficial effects are neglected. Class-$0$ particles leave no progeny. The population $\mathbf Z_n = (Z_n^0,\dots,Z_n^R)$, with $Z_n^r$ the number of class-$r$ particles in generation $n$, is a decomposable multitype Galton–Watson process.

**Theorem.** The population is driven to extinction if $(1-d)R < 1$: the product of the probability of a neutral replication and the maximal replication capacity must fall below $1$. This is a criterion combining a mutational component ($d$) and an ecological component ($R$).

## Expansion

The top class $R$ alone is a single-type Galton–Watson process with mean $R(1-d)$, which decides survival. Lower classes are fed by it and have strictly smaller growth rates, so they cannot sustain the population on their own.

## Sources

- Fernando Antoneli, Francisco Bosco, Diogo Castro, Luiz Mario Janini, "Viral Evolution and Adaptation as a Multivariate Branching Process", in *BIOMAT 2012* (2013), 217–243, <https://doi.org/10.1142/9789814520829_0013>; preprint arXiv:1110.3368, <https://doi.org/10.48550/arXiv.1110.3368>. Numbering of the arXiv version: Section "The Simple Phenotypic Model", Corollary 3.1.
