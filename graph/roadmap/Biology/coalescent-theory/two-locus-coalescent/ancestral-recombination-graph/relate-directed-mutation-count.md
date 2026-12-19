# Directed derived-mutation count

**Definition (Speidel et al., Supplementary Note: Method details, §1, p. 2; §3.1, p. 6).** Let $D$ be the binary matrix of $L$ single-nucleotide polymorphisms (SNPs) observed in $N$ haplotypes. The entry $D_{i\ell}$ is $0$ if haplotype $i$ has the ancestral allele at SNP $\ell$ and $1$ if it has the derived allele. For an ordered pair of haplotypes $i,j$, define

$$
d(i,j)=\bigl|\{\ell\in\{1,\ldots,L\}:D_{i\ell}=1\text{ and }D_{j\ell}=0\}\bigr|.
$$

The count is directed: it need not equal $d(j,i)$.

## Sources

- L. Speidel, M. Forest, S. Shi and S. R. Myers, A method for genome-wide genealogy estimation for thousands of samples, Nat. Genet. 51 (2019), 1321–1329, Supplementary Note: Method details, §1, “Overview of Relate,” p. 2 (directed count), and §3.1, “Assumptions about the input data,” p. 6 (binary coding). <https://doi.org/10.1038/s41588-019-0484-x>
