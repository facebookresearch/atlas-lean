# Nine internal equilibria for recessive alleles

This page concerns two linked diallelic loci selected in opposite directions in two demes that exchange migrants, in the extreme case where each locally favoured allele is completely recessive in the deme where it is favoured. It asks how many internal equilibria can coexist, and which equilibria are stable.

**Model.** Two diallelic loci $\mathsf A$ (alleles $A_1,A_2$) and $\mathsf B$ ($B_1,B_2$) with recombination probability $r\in[0,\tfrac12]$ in a population of two demes $k=1,2$. In deme $k$ the one-locus fitnesses at $\mathsf A$ are $A_1A_1:1+a_k$, $A_1A_2:1+\vartheta_ka_k$, $A_2A_2:1-a_k$ (similarly $b_k,\sigma_k$ at $\mathsf B$), fitness is additive across loci (no epistasis), $a_1>0>a_2$, $b_1>0>b_2$ (selection in opposite directions), $|a_k|+|b_k|<1$, and dominance is intermediate, $|\vartheta_k|,|\sigma_k|\le1$. A fraction $m_k<\tfrac12$ of deme $k$ are immigrants from the other deme each generation; selection and recombination act in each deme, followed by migration.

The locally favoured alleles are $A_1,B_1$ in deme 1 and $A_2,B_2$ in deme 2. $F_0$ denotes the equilibrium without migration at which deme 1 is fixed for $A_1B_1$ and deme 2 for $A_2B_2$, and $F_m$ denotes the internal equilibrium that, for small $m_1,m_2>0$, is the perturbation of $F_0$. An internal equilibrium is one at which all four gametes occur with positive frequency in both demes. A monomorphism is an equilibrium at which both loci are fixed (there are four), and a single-locus polymorphism is a boundary equilibrium at which one locus is fixed and the other is polymorphic. Strong recombination means that $r$ is large relative to the selection coefficients and migration rates.

**Theorem.** If the locally favoured alleles are recessive ($\vartheta_1=\sigma_1=-1$, $\vartheta_2=\sigma_2=1$), nine internal equilibria can coexist when recombination is strong, of which only $F_m$ is stable, simultaneously with the four monomorphisms and four single-locus polymorphisms.

## Sources

- A. Akerman, R. Bürger, "The consequences of dominance and gene flow for local adaptation and differentiation at two linked loci", *Theoretical Population Biology* 94:42–62 (2014), Section 2 (model, equations (2.1)–(2.6)), Section 3.1, <https://doi.org/10.1016/j.tpb.2014.04.001>, PMCID: PMC4045392.
