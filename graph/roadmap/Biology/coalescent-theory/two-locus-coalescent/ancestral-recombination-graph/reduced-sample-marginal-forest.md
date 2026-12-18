# Reduced sample marginal forest

At a fixed genomic position, start with the sample-ancestral marginal forest. Retain every sample and each non-sample with at least two children in that forest. The parent of a retained vertex is the first other retained vertex encountered on the path toward its original root, if there is one; otherwise the vertex is a root. In particular, if there are exactly two samples and one is the sole child of the other in the sample-ancestral forest, the reduced forest is the two-vertex chain with the same parent and child.

## Depends on

- [Sample-ancestral marginal forest](sample-ancestral-marginal-forest.md)

## Proof depends on

None.

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, doi:10.1371/journal.pcbi.1006581, Fig. 4 and section “Tree sequence simplification,” properties 1–2, pp. 11–12.
