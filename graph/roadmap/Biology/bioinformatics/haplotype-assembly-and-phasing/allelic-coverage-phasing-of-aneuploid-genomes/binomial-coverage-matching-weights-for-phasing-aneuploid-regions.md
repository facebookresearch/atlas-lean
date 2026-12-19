# Binomial coverage-matching weights for phasing aneuploid regions

**Setting.** For SNPs $s_i$ and $s_j$ in different haplotype fragments, with allele coverages $c(s_i^a),c(s_i^b)$ and $c(s_j^a),c(s_j^b)$, set $p_i^x=c(s_i^x)/c(s_i)$ for $x\in\{a,b\}$, with $c(s_i)=c(s_i^a)+c(s_i^b)$ (so $p_i^b=1-p_i^a$ when $c(s_i)\ne 0$), and $p(s_j^x)=c(s_j^x)/c(s_j)$ with $c(s_j)=c(s_j^a)+c(s_j^b)$.

**Conventions.** Throughout, $\log 0=\log 1=0$ and $x/0=0$. So a proportion is $0$ when its SNP has zero total coverage, the component $w_i(s_i^x,s_j^y)$ below is $0$ when $p_i^x$ is $0$ or $1$ or when $p(s_j^y)=0$, likewise for the symmetric components, and when all four edge weights are $0$ the normalized weights are all $0$.

**Weights.** For the relative phase "$aa|bb$" (allele $a$ of $s_i$ on the same homolog as allele $a$ of $s_j$), the edge components are

$$
w_i(s_i^a,s_j^a)=\frac{-1}{p(s_j^a)\log p_i^a},\qquad w_i(s_i^b,s_j^b)=\frac{-1}{p(s_j^b)\log p_i^b},
$$

and symmetric components $w_j$ are computed with the roles of $s_i$ and $s_j$ exchanged; the edge weight is $w=w_i+w_j$. The cross edges for "$ab|ba$" are built the same way, with $w_i(s_i^a,s_j^b)=-1/(p(s_j^b)\log p_i^a)$ and $w_i(s_i^b,s_j^a)=-1/(p(s_j^a)\log p_i^b)$. For each of the four edges, set $v=w/\sum w$, where the sum is over those four edges.

**Decision rule.** Let $W_{\rm cis}=v(s_i^a,s_j^a)+v(s_i^b,s_j^b)$ and $W_{\rm trans}=v(s_i^a,s_j^b)+v(s_i^b,s_j^a)$. The edges between $s_i$ and $s_j$ are retained if and only if $\min(W_{\rm cis},W_{\rm trans})/\max(W_{\rm cis},W_{\rm trans})$ is at most a threshold. If all four weights are zero, this ratio is zero, so the edges are retained exactly when the threshold is nonnegative.

## Remarks

In an aneuploid region the two homologs have different copy numbers, so reads covering a heterozygous SNP split unevenly between its alleles, and alleles on the same homolog show similar coverage proportions.

See [Binomial log-likelihood and normalization of the coverage-matching weights](edge-weights-spec.md) for the binomial model and the normalization result.

The original pipeline uses the threshold 0.4. Phasing the resulting coverage matching graph is a minimum multiple s-t cut.

## Expansion

When both alleles of each SNP have positive coverage, each normalized log-likelihood term is negative, so the corresponding weight component is positive. Normalizing by total coverage removes locus-level biases of Hi-C coverage (GC content, mappability, restriction-site density), leaving only the allelic ratio. In balanced regions ($p\approx 1/2$) both phases receive similar weight and the ambiguity filter drops the edges, which is why such regions need linkage-disequilibrium information instead. A related coverage-ratio scan corrects switch errors inside fragments, using prefix and suffix counts of SNPs whose coverage favors each haplotype.

## Sources

- Pan W, Gong D, Sun D, Luo H. HiCancer: accurate and complete cancer genome phasing with Hi-C reads. *Scientific Reports* 11 (2021) 6609. <https://doi.org/10.1038/s41598-021-86104-6>. PMCID: PMC7987978. Methods, Step 3 (switching error correction; assembly of haplotype fragments and gap filling).
