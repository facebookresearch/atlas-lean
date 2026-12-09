# Unique stable equilibrium under weak migration

This page concerns two linked diallelic loci selected in opposite directions in two demes that exchange migrants, with dominance strictly intermediate at both loci and in both demes. It asks how many internal equilibria exist when migration is weak, and whether one of them attracts all trajectories.

**Model.** Two diallelic loci $\mathsf A$ (alleles $A_1,A_2$) and $\mathsf B$ ($B_1,B_2$) with recombination probability $r\in[0,\tfrac12]$ in a population of two demes $k=1,2$. In deme $k$ the one-locus fitnesses at $\mathsf A$ are $A_1A_1:1+a_k$, $A_1A_2:1+\vartheta_ka_k$, $A_2A_2:1-a_k$ (similarly $b_k,\sigma_k$ at $\mathsf B$), fitness is additive across loci (no epistasis), $a_1>0>a_2$, $b_1>0>b_2$ (selection in opposite directions), $|a_k|+|b_k|<1$, and dominance is intermediate, $|\vartheta_k|,|\sigma_k|\le1$. A fraction $m_k<\tfrac12$ of deme $k$ are immigrants from the other deme each generation; selection and recombination act in each deme, followed by migration.

Without migration ($m_1=m_2=0$) the demes evolve independently and each becomes fixed for its fittest haplotype. $F_0$ denotes the resulting equilibrium of the two-deme system, at which deme 1 is fixed for the locally favoured haplotype $A_1B_1$ and deme 2 for $A_2B_2$, so that every allele is present in the population as a whole. An internal (fully polymorphic) equilibrium is an equilibrium at which every allele $A_1,A_2,B_1,B_2$ is present with positive frequency; monomorphisms and single-locus polymorphisms, at which at least one locus is fixed, lie on the boundary of the state space. Weak migration means that the migration rates $m_1,m_2$ are small relative to the recombination probability, which is then positive, $0<r\le\tfrac12$, and relative to the fitness differences between genotypes.

**Theorem.** If dominance is strictly intermediate, $-1<\vartheta_k,\sigma_k<1$ for $k=1,2$, then for sufficiently small $m_1,m_2>0$ there is a unique internal equilibrium $F_m$, a perturbation of the fully polymorphic equilibrium $F_0$ in which each deme is fixed for its locally favoured haplotype, and $F_m$ is globally asymptotically stable.

## Expansion

The proof uses that without migration all 16 equilibria are hyperbolic when dominance is strictly intermediate, so by Karlin–McGregor perturbation each persists as at most one nearby equilibrium; the unstable full and single-locus polymorphisms leave the simplex, leaving $F_m$, and global stability follows from Bürger's general weak-migration theorem for multilocus additive fitness. At the boundary cases $\vartheta_1=1$ or $\sigma_1=-1$ (and the mirror cases) hyperbolicity fails and allele frequencies scale with $\sqrt m$, as in mutation–selection balance with dominant alleles.

## Sources

- A. Akerman, R. Bürger, "The consequences of dominance and gene flow for local adaptation and differentiation at two linked loci", *Theoretical Population Biology* 94:42–62 (2014), Section 3.1, <https://doi.org/10.1016/j.tpb.2014.04.001>, PMCID: PMC4045392.
