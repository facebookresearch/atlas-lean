# Strong migration and average overdominance

This page concerns two linked diallelic loci selected in opposite directions in two demes, when migration is much stronger than selection and recombination, so that the demes are well mixed. It asks under which conditions on spatially averaged dominance a fully polymorphic equilibrium can be stably maintained for arbitrarily strong migration.

**Model.** Two diallelic loci $\mathsf A$ (alleles $A_1,A_2$) and $\mathsf B$ ($B_1,B_2$) with recombination probability $r\in[0,\tfrac12]$ in a population of two demes $k=1,2$. In deme $k$ the one-locus fitnesses at $\mathsf A$ are $A_1A_1:1+a_k$, $A_1A_2:1+\vartheta_ka_k$, $A_2A_2:1-a_k$ (similarly $b_k,\sigma_k$ at $\mathsf B$), fitness is additive across loci (no epistasis), $a_1>0>a_2$, $b_1>0>b_2$ (selection in opposite directions), $|a_k|+|b_k|<1$, and dominance is intermediate, $|\vartheta_k|,|\sigma_k|\le1$. A fraction $m_k<\tfrac12$ of deme $k$ are immigrants from the other deme each generation; selection and recombination act in each deme, followed by migration.

Migration is strong relative to selection and recombination: the selection coefficients $a_k,b_k$ and the recombination probability $r$ are of order $\epsilon$, while the migration rates $m_1,m_2>0$ (migration in both directions) stay fixed, and $\epsilon\to0$. The backward migration matrix has diagonal entries $1-m_1$, $1-m_2$ and off-diagonal entries $m_1$ (row 1) and $m_2$ (row 2); its leading left eigenvector, normalized to sum one, is $\kappa=(\kappa_1,\kappa_2)$ with $\kappa_1=m_2/(m_1+m_2)$, $\kappa_2=m_1/(m_1+m_2)$. The spatially averaged coefficients are $\bar a=\kappa_1a_1+\kappa_2a_2$ and $\overline{\vartheta a}=\kappa_1\vartheta_1a_1+\kappa_2\vartheta_2a_2$ (similarly $\bar b$, $\overline{\sigma b}$), so that the averaged fitness contributions at $\mathsf A$ are $\bar a$ for $A_1A_1$, $\overline{\vartheta a}$ for $A_1A_2$ and $-\bar a$ for $A_2A_2$. Locus $\mathsf A$ shows average overdominance if the heterozygote is fitter than both homozygotes after this averaging, $\overline{\vartheta a}>|\bar a|$ (similarly $\overline{\sigma b}>|\bar b|$ at $\mathsf B$). A fully polymorphic equilibrium is one at which every allele is present with positive frequency.

**Theorem.** If migration is strong relative to selection and recombination, a stable fully polymorphic equilibrium exists for arbitrarily strong migration if and only if both loci show average overdominance (heterozygotes fitter than both homozygotes after averaging fitnesses over demes with the leading left eigenvector of the backward migration matrix); it is then globally asymptotically stable. Under intermediate dominance without average overdominance, no polymorphism is maintained under strong migration.

## Expansion

This is the strong-migration limit: the demes mix, and the dynamics reduce to a panmictic two-locus selection–recombination system with spatially averaged fitnesses, which preserves a polymorphism only through heterozygote advantage.

## Sources

- A. Akerman, R. Bürger, "The consequences of dominance and gene flow for local adaptation and differentiation at two linked loci", *Theoretical Population Biology* 94:42–62 (2014), Section 3.2, <https://doi.org/10.1016/j.tpb.2014.04.001>, PMCID: PMC4045392.
