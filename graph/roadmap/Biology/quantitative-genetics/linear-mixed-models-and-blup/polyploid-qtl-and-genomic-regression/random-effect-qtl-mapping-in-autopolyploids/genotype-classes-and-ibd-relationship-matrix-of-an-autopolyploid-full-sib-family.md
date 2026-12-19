# Genotype classes and IBD relationship matrix of an autopolyploid full-sib family

Let $m \ge 2$ be even and consider a cross between two autopolyploid parents of ploidy $m$ whose $2m$ homologous copies at a locus carry distinct labels ($a, b, \dots$ in one parent, $g, h, \dots$ in the other). Under random bivalent pairing, each parent transmits a gamete consisting of $m/2$ of its $m$ copies, every such subset with equal probability, the two parents independently; the genotype of an offspring is the set of copies it receives, with [law](../../genotype-law.md) determined by these choices.

**Proposition.**

1. Each parent has $\binom{m}{m/2}$ gametes, and the set of copies an offspring receives from either parent equals each gamete with probability $1/\binom{m}{m/2}$. The full-sib family has $p = \binom{m}{m/2}^2$ [genotype classes](../../genotype-classes.md), each with probability $1/p$ (every other set of copies has probability $0$): $p = 36$ for tetraploids, $p = 400$ for hexaploids and $p = 4900$ for octoploids.
2. Define the $p \times p$ [shared-copy matrix](../../shared-copy-matrix.md) $\Pi$ by $\Pi_{jj'} = (\text{number of labelled copies shared by genotypes } j \text{ and } j')/m$. Then $\Pi_{jj} = 1$, $\Pi_{jj'} \in \{0, 1/m, \dots, 1\}$, and $\Pi$ is positive semidefinite: writing $\mathbf 1_j \in \{0,1\}^{2m}$ for the indicator of the copies in genotype $j$, $\Pi_{jj'} = \mathbf 1_j^\top \mathbf 1_{j'}/m$.
3. For every real matrix $Z$ indexed by individuals $i$ and genotype classes $j$, the [IBD relationship matrix](../../ibd-relationship-matrix.md)

    $$G = Z \Pi Z^\top, \qquad G_{ii'} = \sum_{j,j'=1}^{p} Z_{ij} Z_{i'j'}\, \Pi_{jj'},$$

    is positive semidefinite. In the application, $Z_{ij} = \Pr(\text{individual } i \text{ has genotype } j \mid \text{map})$ at a putative QTL $q$, and $G = G_q$. If the entries of $Z$ are nonnegative and every row sums to $1$, then every entry of $G$ lies in $[0, 1]$, and $G_{ii} = 1$ exactly when $Z_{ij} = 1$ for some $j$. If $J$ and $J'$ are independent random genotypes with $\Pr(J = j) = Z_{ij}$ and $\Pr(J' = j) = Z_{i'j}$ for every $j$, then $G_{ii'}$ is the expected fraction $|J \cap J'|/m$ of the $m$ copies of $i$ that are identical by descent with copies of $i'$. At $i = i'$ this concerns two independent draws from the row $Z_i$, not the genotype of $i$ paired with itself: every copy of $i$ is identical by descent with a copy of $i$, while $G_{ii} = 1$ only when some $Z_{ij} = 1$.

## Sources

- G. da Silva Pereira, D. C. Gemenet, M. Mollinari et al., "Multiple QTL mapping in autopolyploids: a random-effect model approach with application in a hexaploid sweetpotato full-sib population", Genetics (2020), <https://doi.org/10.1534/genetics.120.303080>, PMCID PMC7337090 (QTL mapping analyses, definition of $\Pi$ and $G_q$).
