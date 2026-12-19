# Termination of Relate's exact tree builder

**Theorem (Speidel et al., Supplementary Note: Method details, §2.3, Proposition 2.2, pp. 5–6).** Let a finite, nonempty set of sampled haplotypes lie at the leaves of a single rooted gene tree. Assume that for each observed SNP, its derived-allele carriers are exactly the sampled leaves descended from some branch. Start with one cluster per haplotype. For distinct clusters $A$ and $B$, let $d(A,B)$ be the average, over $i\in A$ and $j\in B$, of the number of SNPs with the derived allele in $i$ and the ancestral allele in $j$. At each step with more than one cluster, choose distinct current clusters $A$ and $B$ satisfying, for every other current cluster $C$,

$$
d(A,B)\le d(A,C)\qquad\text{and}\qquad d(B,A)\le d(B,C),
$$

and replace them with $A\cup B$.

The exact tree builder finds such a pair at every step with more than one cluster and terminates with a single cluster containing all haplotypes.

## Depends on

- [Relate's average distance between clusters](relate-cluster-distance.md)

## Proof depends on

- [Relate joins SNP carriers before mixing them with noncarriers](relate-carriers-first.md)

## Sources

- L. Speidel, M. Forest, S. Shi and S. R. Myers, A method for genome-wide genealogy estimation for thousands of samples, Nat. Genet. 51 (2019), 1321–1329, Supplementary Note: Method details, §2.1, Eqs. (1)–(2), p. 3 (merge rule and distance), and §2.3, Proposition 2.2 and Eqs. (8)–(10), pp. 5–6. <https://doi.org/10.1038/s41588-019-0484-x>
