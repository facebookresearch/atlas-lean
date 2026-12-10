# Three regimes of the simple phenotypic model

This page classifies the long-run fate of a viral population in the simple phenotypic branching model, where particles are grouped by replication capacity and copies can only lose capacity. It asks for which deleterious-effect probabilities and maximal replication capacities the virus dies out or survives.

**Model.** Viral particles are classified by their replication capacity $r \in \{0,1,\dots,R\}$, where $R$ is the maximal capacity. In each generation a particle of class $r$ produces exactly $r$ progeny. Independently, each copy suffers a deleterious effect with probability $d \in (0,1]$, becoming class $r-1$, or a neutral effect with probability $c = 1 - d$, staying in class $r$. Beneficial effects are neglected. Class-$0$ particles leave no progeny. The particle of class $r$ thus has a binomial offspring law $(\mathrm{Bin}(r,d)$ copies of class $r-1$, the rest of class $r)$, where $\mathrm{Bin}(r,d)$ is the number of successes in $r$ independent trials of success probability $d$. The population $\mathbf Z_n = (Z_n^0,\dots,Z_n^R)$, with $Z_n^r$ the number of class-$r$ particles in generation $n$, is a decomposable multitype Galton–Watson process. Its mean matrix $\mathbf M$, with entries $M_{ij} = \mathbb E(Z_1^i \mid Z_0^j = 1)$, the expected number of class-$i$ offspring of one class-$j$ particle, is triangular with eigenvalues

$$\lambda_r = r(1-d), \qquad r = 0,\dots,R,$$

so the Malthusian parameter, the spectral radius $\varrho(\mathbf M)$ (the largest absolute value of an eigenvalue of $\mathbf M$), is $m = \varrho(\mathbf M) = R(1-d)$.

**Theorem.** Starting with at least one particle of maximal class $R$, the process is subcritical if $R(1-d) < 1$, so the virus goes extinct almost surely in finite time. It is critical if $R(1-d) = 1$, with almost sure extinction. It is supercritical if $R(1-d) > 1$: the virus survives with positive probability and then grows like $m^n$. The extinction threshold in the $(d,R)$ plane is the curve $R = 1/(1-d)$.

## Expansion

Since a class-$r$ particle has $r$ offspring, of which a $\mathrm{Bin}(r, 1-d)$ number stay in class $r$, the mean matrix has $M_{rr} = r(1-d)$ on the diagonal and $M_{r,r-1} = rd$ below it. It is triangular, so its eigenvalues are the diagonal entries. The top class $R$ alone is a single-type Galton–Watson process with mean $R(1-d)$, which decides survival. Lower classes are fed by it and have strictly smaller growth rates, so they cannot sustain the population on their own. Sevastyanov's classification of decomposable multitype processes gives the regimes.

## Sources

- Fernando Antoneli, Francisco Bosco, Diogo Castro, Luiz Mario Janini, "Viral Evolution and Adaptation as a Multivariate Branching Process", in *BIOMAT 2012* (2013), 217–243, <https://doi.org/10.1142/9789814520829_0013>; preprint arXiv:1110.3368, <https://doi.org/10.48550/arXiv.1110.3368>. Numbering of the arXiv version: Section "The Simple Phenotypic Model", Theorem 3.1.
