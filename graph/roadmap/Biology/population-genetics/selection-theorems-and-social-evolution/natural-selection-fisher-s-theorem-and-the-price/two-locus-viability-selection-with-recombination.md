# Diploid two-locus viability selection followed by meiosis

Order gametes as $AB,Ab,aB,ab$, with frequency vector $x$ on the
probability simplex. Random mating forms ordered genotypes with
frequencies $x_ix_j$. Let $w_{ij}=w_{ji}\ge0$ be their viabilities,
with $w_{14}=w_{23}=\gamma$, and let $r\in[0,1/2]$ be the recombination
fraction in meiosis. Write $w_i=\sum_jw_{ij}x_j$,
$\bar w=\sum_ix_iw_i>0$, $D=x_1x_4-x_2x_3$ and
$e=(1,-1,-1,1)$. In each surviving adult, meiosis samples a homologue
uniformly at the first locus and switches to the other homologue with
probability $r$ at the second. The resulting gamete frequencies are

$$x_i'=\frac{x_iw_i-e_ir\gamma D}{\bar w}.$$

This is a probability vector. If all $w_{ij}$ equal a single constant
$c>0$, then $x_i'=x_i-e_irD$. At $r=0$ this is the four-allele
viability-selection recursion $x_i'=x_iw_i(x)/\bar w$.
The model is not, in general, obtained by applying the haploid
recombination map to the selected gamete marginals $x_iw_i/\bar w$.

## Background

- [Neutral recombination identity](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine-eq-sub.md)
- [Selection normalization](select.md)

## Sources

- R. C. Lewontin and K. Kojima, "The evolutionary dynamics of complex polymorphisms", Evolution 14 (1960), 458–472, <https://doi.org/10.2307/2405995>.
