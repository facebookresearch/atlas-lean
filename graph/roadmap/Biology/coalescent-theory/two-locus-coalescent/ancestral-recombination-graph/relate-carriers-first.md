# Relate joins SNP carriers before mixing them with noncarriers

**Lemma (Speidel et al., Supplementary Note: Method details, §2.3, Proposition 2.1, pp. 4–5).** Let a finite, nonempty set of sampled haplotypes lie at the leaves of a single rooted gene tree. Assume that for each observed SNP, the haplotypes carrying the derived allele are exactly the sampled leaves descended from some branch. For haplotypes $i,j$, let $d(i,j)$ count the observed SNPs at which $i$ carries the derived allele and $j$ carries the ancestral allele. For distinct clusters $A,B$, let $d(A,B)$ be the average of $d(i,j)$ over $i\in A$ and $j\in B$. Start with one cluster per haplotype. Replace two distinct current clusters $A,B$ by $A\cup B$ only if, for every other current cluster $C$,

$$
d(A,B)\le d(A,C)\qquad\text{and}\qquad d(B,A)\le d(B,C).
$$

For any observed SNP, no cluster can contain both carriers and noncarriers of its derived allele before all its carriers have been joined in one cluster.

Fix a SNP, with carriers $i,j$ and noncarrier $h$. Any SNP counted in $d(i,j)$ has a branch below the focal SNP's branch: its branch contains $i$ but not $j$, whereas the focal branch contains both. That SNP is therefore also counted in $d(i,h)$, which additionally counts the focal SNP. Thus $d(i,j)<d(i,h)$. Before the first mixed cluster forms, averaging this strict inequality over haplotypes gives $d(A,B)<d(A,C)$ for distinct carrier clusters $A,B$ and any noncarrier cluster $C$. If the carriers still occupy more than one cluster, the proposed merge of $A$ with $C$ therefore fails the merge rule.

## Depends on

- [Directed derived-mutation count](relate-directed-mutation-count.md)
- [Relate's average distance between clusters](relate-cluster-distance.md)

## Sources

- L. Speidel, M. Forest, S. Shi and S. R. Myers, A method for genome-wide genealogy estimation for thousands of samples, Nat. Genet. 51 (2019), 1321–1329, Supplementary Note: Method details, §2.1, Eq. (1), p. 3 (exact merge rule), and §2.3, Proposition 2.1 and Eqs. (6)–(7), pp. 4–5. <https://doi.org/10.1038/s41588-019-0484-x>
