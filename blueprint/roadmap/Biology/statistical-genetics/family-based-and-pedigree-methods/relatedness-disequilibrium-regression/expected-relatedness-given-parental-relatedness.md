# Expected relatedness given parental relatedness

This page asks what the relatedness of two individuals is expected to be once the relatedness of their parents is known, and what produces the variation around that expectation. It names that variation, which relatedness disequilibrium regression (RDR) uses to estimate heritability.

Consider pairs $i, j$ of individuals whose parents are genotyped. Let $[R]_{ij}$ be the realized (identity-by-descent) relatedness of $i$ and $j$, the fraction of the genome they share in segments inherited from a common ancestor, and $[R_{\mathrm{par}}]_{ij}$ the relatedness of the parents of $i$ with the parents of $j$. $\mathbb E\bigl(\cdot \mid \cdot\bigr)$ denotes conditional expectation. Random segregation is the random Mendelian segregation of DNA in a parent during meiosis: whether a child inherits one or the other parental copy of a piece of DNA is like the toss of a fair coin. A direct ancestor of an individual is, for example, its parent or grandparent.

**Lemma.** For pairs in which neither is a direct ancestor of the other,

$$\mathbb E\bigl([R]_{ij} \mid [R_{\mathrm{par}}]_{ij}\bigr) = \tfrac12 [R_{\mathrm{par}}]_{ij},$$

and the deviation $[R]_{ij} - \tfrac12 [R_{\mathrm{par}}]_{ij}$, the relatedness disequilibrium, is produced by random segregation in the parents.

## Depends on

None.

## Proof depends on

None.

## Expansion

The construction parallels the transmission disequilibrium test: offspring genotype equals half the parental genotype sum plus segregation noise, and the TDT conditions on parental genotype; RDR conditions on parental relatedness instead.

## Sources

- A. I. Young, M. L. Frigge, D. F. Gudbjartsson, et al., "Relatedness disequilibrium regression estimates heritability without environmental bias", *Nature Genetics* (2018), <https://doi.org/10.1038/s41588-018-0178-9> (PMC6130754; section "Environmental bias properties of RDR"; Figure 1).
