# Tagging Ratio

For $M_C$ causal variants and $M_T$ score SNPs, minor-allele frequencies
$p_{k,l}$ of the score SNPs and LD correlations $r_{jk,l}$ between causal variant $j$ and score
SNP $k$ in population $l$, the quotient

$$\frac{\sum_{k} \sqrt{p_{k,1}(1-p_{k,1}) / \bigl(p_{k,0}(1-p_{k,0})\bigr)}\;
\sum_{j} r_{jk,0}\, r_{jk,1}}{\sum_{k} \sum_{j} r_{jk,0}^2},$$

with $j$ ranging over the $M_C$ causal variants and $k$ over the $M_T$ score SNPs. The indices
$0, 1$ stand for the source's populations $1, 2$. A quotient by $0$ is taken to be $0$, inside
the square root as well as for the whole ratio, and the square root of a negative number is
taken to be $0$.
