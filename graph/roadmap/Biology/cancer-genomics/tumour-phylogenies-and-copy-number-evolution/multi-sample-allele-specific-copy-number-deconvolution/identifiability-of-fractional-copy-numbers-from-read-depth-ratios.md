# Identifiability of fractional copy numbers from read-depth ratios

**Setting.** Fix a [copy-number mixture](copy-number-mixture.md) with a set of segments $s$, a finite set of clones $i$ containing one normal clone $i_0$, and a set of samples $p$ (the source has $m$ segments, $n$ clones, clone $1$ being the normal one, and $k$ samples). Clone $i$ carries $a_{s,i}$ copies of allele A and $b_{s,i}$ copies of allele B of segment $s$, natural numbers with $(a_{s,i_0}, b_{s,i_0}) = (1,1)$ for every segment $s$, and its total copy number there is $c_{s,i} = a_{s,i} + b_{s,i}$. Sample $p$ is a mixture with clone proportions $u_{i,p} \ge 0$, $\sum_i u_{i,p} = 1$. The [total](fractional-copy-number.md), [A-allele](fractional-copy-number-a.md) and [B-allele](fractional-copy-number-b.md) fractional copy numbers of segment $s$ in sample $p$ are

$$f_{s,p} = \sum_i c_{s,i}\,u_{i,p}, \qquad f^A_{s,p} = \sum_i a_{s,i}u_{i,p},\qquad f^B_{s,p} = \sum_i b_{s,i}u_{i,p},$$

and its [**B-allele frequency**](b-allele-frequency.md) is $\beta_{s,p} = f^B_{s,p}/f_{s,p}$, taken to be $0$ when $f_{s,p} = 0$. A segment $s'$ is *clonal* with total copy number $\omega_{s'}$ (a natural number) when $c_{s',i} = \omega_{s'}$ in every tumour clone, that is in every clone $i \ne i_0$.

**Theorem.** Let $r_{s,p}$ be real numbers (the read-depth ratios against a matched normal sample) and $\gamma_p$ a real scale factor for each sample $p$, with no sign hypothesis, such that $f_{s,p} = \gamma_p\, r_{s,p}$ for every segment $s$ and sample $p$. Then:

1. the B-allele frequency splits the fractional copy number: $f^A_{s,p} = (1 - \beta_{s,p}) f_{s,p}$ and $f^B_{s,p} = \beta_{s,p} f_{s,p}$ for every $s$ and $p$;
2. if a segment $s'$ has $c_{s',i} = 2$ in every clone $i$, the normal one included, then in every sample $p$, $\gamma_p = 2/r_{s',p}$ and $f_{s,p} = 2\,r_{s,p}/r_{s',p}$ for every segment $s$;
3. if $s'$ and $z'$ are clonal segments with total copy numbers $\omega_{s'}$ and $\omega_{z'}$, then in every sample $p$ with $r_{s',p}(\omega_{z'} - 2) \ne r_{z',p}(\omega_{s'} - 2)$, writing $D_p = r_{s',p}(\omega_{z'} - 2) - r_{z',p}(\omega_{s'} - 2)$, all subtractions in this item being in $\mathbb R$,

    $$\gamma_p = \frac{2(\omega_{z'} - \omega_{s'})}{D_p} \qquad\text{and}\qquad f_{s,p} = \frac{2(\omega_{z'} - \omega_{s'})\,r_{s,p}}{D_p} \quad\text{for every segment } s.$$

In items 2 and 3 the expression for $\gamma_p$ involves only the read-depth ratios of sample $p$ and the data $s'$, or $s'$, $z'$, $\omega_{s'}$ and $\omega_{z'}$, so it is the same for every mixture that satisfies the hypotheses, whatever its other copy numbers and its clone proportions.

## Remarks

The source's claims beyond the statement above. The article states the condition of item 3 for all samples (Methods, "Inference of allele-specific fractional copy numbers", Theorem 1). The supplement also assumes $\omega_{s'} \ne \omega_{z'}$ in the two-segment case (Supplementary Method 3, Theorem 1). For its inference heuristic, HATCHet uses the largest cluster with B-allele frequency near $1/2$ across samples as a candidate for state $(1,1)$ without a whole-genome duplication. Under the model of a single duplication shared by all tumour clones, it instead uses a balanced cluster as a candidate for $(2,2)$ and seeks another clonal cluster with a different state, such as $(2,0)$ or $(2,1)$ (Methods, discussion following Theorem 1; Supplementary Method 3, §3.2).

## Sources

- S. Zaccaria and B. J. Raphael, "Accurate quantification of copy-number aberrations and whole-genome duplications in multi-sample tumor sequencing data", Nature Communications 11 (2020), 4301, <https://doi.org/10.1038/s41467-020-17967-y>. Methods: "HATCHet algorithm"; "Inference of allele-specific fractional copy numbers", Theorem 1 and following discussion. Supplementary Method 1, Eqs. (5), (8), (11) and (13); Supplementary Method 3, Theorem 1 and its proof, the paragraph after Corollary 2, and §3.2.
