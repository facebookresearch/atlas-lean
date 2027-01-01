# Poisson placement of mutations on genealogy edges

Fix the node and edge tables of a [valid tree sequence](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/is-valid.md). Use continuous genomic positions and measure time backwards from the present. An edge $e$ spans a genomic interval $[a_e,b_e)$ with $a_e<b_e$ and joins a child of age $s_e$ to a parent of age $t_e>s_e$. Let $\mu\ge 0$ be a constant mutation rate per unit genomic length per unit time.

Conditional on these tables, the Poisson placement law samples the following configuration independently on each edge:

1. Draw the number of mutations $N_e$ from the Poisson law of mean $\mu(b_e-a_e)(t_e-s_e)$.
2. Given $N_e=m$, draw $m$ independent position–time pairs, each uniform on $[a_e,b_e)\times[s_e,t_e)$. For $m=0$ the configuration is empty.

For a piecewise constant rate along the genome, use this rule separately on each constant-rate part of the edge's interval with its own rate. The output specifies where and when mutations occur, not their ancestral or derived alleles.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)
- [Valid tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/is-valid.md)
- [Independent Poisson branch counts](../poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)

## Sources

- F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*, Genetics 220(3) (2022), iyab229, Appendix, “Mutation generation,” first two paragraphs (continuous Poisson model, not the floating-point rule for repeated positions). <https://doi.org/10.1093/genetics/iyab229>
