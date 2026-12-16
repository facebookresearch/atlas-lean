# Maximum credible population allele frequency, dominant model

For a disorder of prevalence $\pi$, a maximum allelic contribution $A$, the largest fraction of the cases attributable to one variant, and a penetrance $\phi$, the **maximum credible population allele frequency** under the dominant model is

$$q_{\max} = \frac{\pi\, A}{2\,\phi},$$

the largest frequency $\pi A$ of the cases attributable to one variant, divided by the $2$ chromosomes of an individual and by the penetrance; it is $0$ when $\phi = 0$.

## Remarks

This is the formula of Whiffin et al. in their Results ("Defining maximum credible population AF", $1/500 \times 1/2 \times 0.02 \times 1/0.5 = 4.0 \times 10^{-5}$) and in the legend of their Table 1 (case frequency $\times$ disease prevalence $\times$ $1/2$ $\times$ $1/$variant penetrance). The formula displayed in their Materials and Methods and in their Supplementary Methods ("The statistical model"), maximum credible population AF $=$ prevalence $\times$ maximum allelic contribution $\times$ $1/$penetrance, omits the factor $1/2$. Read as a bound on the frequency $q$ of a variant, $q \le q_{\max}$ holds only to first order in $q$: see [Maximum credible population allele frequency for a Mendelian variant](maximum-credible-population-allele-frequency.md).

## Sources

- N. Whiffin, E. Minikel, R. Walsh et al., "Using high-resolution variant frequencies to empower clinical genome interpretation", Genetics in Medicine 19 (2017), 1151–1158, Materials and Methods ("Defining the statistical framework"), Results ("Defining maximum credible population AF", Table 1) and Supplementary Methods ("The statistical model"), <https://doi.org/10.1038/gim.2017.26> (PMC5563454).
