# Castle-Wright-Lande minimum number of loci

Crossing two inbred lines, the squared difference of line means over eight times the F2 segregation variance never exceeds the number of unlinked additive loci, with equality only for equal effects with all increasing alleles in one line.

Let two inbred lines differ at $n\ge1$ unlinked loci without dominance or epistasis, where at locus $j$ the two homozygotes differ by $2a_j$ with $a_j>0$, line 1 carries the increasing allele where $\varepsilon_j=+1$ and the decreasing allele where $\varepsilon_j=-1$; let $D=\mu_1-\mu_2$ and let $\sigma_s^2=\sigma_{F_2}^2-\sigma_E^2=\sum_ja_j^2/2$ be the F2 segregation variance.

**Theorem (Castle and Wright; Lande, 1981).** Under the hypotheses above

$$
n_e:=\frac{D^2}{8\sigma_s^2}=\frac{\bigl(\sum_j\varepsilon_ja_j\bigr)^2}{\sum_ja_j^2}\le n,
$$

with equality if and only if all $a_j$ are equal and all $\varepsilon_j$ are equal. With opposite signs $n_e$ can be far below the number of loci; linkage and dominance change $\sigma_s^2$ in model-specific ways and are outside this inequality.

## Depends on

None.

## Proof depends on

- [Fisher's variance decomposition](../../fisher-s-decomposition-of-genetic-variance/gen-var-eq-add-var-add-dom-var.md)
- [Additive genetic variance](../../fisher-s-decomposition-of-genetic-variance/add-var.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Line-cross means and segregation variance at n loci.
2. Cauchy-Schwarz bound giving n_e <= n.
3. Equality conditions and backcross variants.

## Sources

- [R. Lande, *The minimum number of genes contributing to quantitative variation between and within populations*, Genetics 99 (1981), 541-553](https://doi.org/10.1093/genetics/99.3-4.541)
