# Relate's average distance between clusters

**Definition (Speidel et al., Supplementary Note: Method details, §2.1, Eq. (2), p. 3).** Let $A$ and $B$ be two distinct, nonempty clusters in a partition of the sampled haplotypes. For $i\in A$ and $j\in B$, let $d(i,j)$ be the number of observed SNPs at which $i$ carries the derived allele and $j$ carries the ancestral allele. The distance from $A$ to $B$ is the average of these counts over all ordered pairs from $A$ to $B$:

$$
d(A,B)=\frac{1}{|A|\,|B|}\sum_{i\in A}\sum_{j\in B}d(i,j).
$$

## Depends on

- [Directed derived-mutation count](relate-directed-mutation-count.md)

## Sources

- L. Speidel, M. Forest, S. Shi and S. R. Myers, A method for genome-wide genealogy estimation for thousands of samples, Nat. Genet. 51 (2019), 1321–1329, Supplementary Note: Method details, §2.1, “Hierarchical Clustering,” Eq. (2), p. 3. <https://doi.org/10.1038/s41588-019-0484-x>
