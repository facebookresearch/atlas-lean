# Exact one-generation decline in mean fertility

Consider one autosomal locus with two alleles and genotype order $(AA,Aa,aa)$. Both sexes
start with Hardy–Weinberg proportions $x=(1/4,1/2,1/4)$ at allele frequency $1/2$. Let $r,s$
be distinct nonnegative real numbers. The fertility matrix $f$ has entries
$f(AA,aa)=f(aa,AA)=r$ and all other entries equal to $s$.

For a common adult distribution $y$, the mean fertility under random encounter is
$\bar f(y,y)=\sum_{i,j} y_i y_j f(i,j)$, summing over ordered pairs of parental genotypes.
Let $z$ be the fertility-weighted Mendelian zygote law from $x$. Use $z$ as the next adult
distribution in both sexes, with the same fertility matrix.

With $D=r+7s$, mean fertility falls by exactly

$$
\bar f(x,x)-\bar f(z,z)=\frac{(r-s)^2(r+15s)}{8D^2}>0.
$$

- For $r=1$ and $s=0$, the initial mean is $1/8$ and $z=(0,1,0)$. The heterozygote frequency
  is $1$, above the Hardy–Weinberg maximum of $1/2$. The next mean is zero, so a further
  zygote law cannot be normalized.
- For $r=9$ and $s=1$, all fertilities are positive, $z=(1/8,3/4,1/8)$, and mean fertility
  falls from $2$ to $5/4$.

## Depends on

- [The fertility-weighted zygote law](zygote-law.md), defined only for positive mean fertility
- [Hardy–Weinberg frequency of the heterozygote](../../hardy-weinberg-law/offspring-heterozygote.md) for the unweighted comparison

## Proof depends on

- [Opposite-homozygote fertility shifts the zygote law](opposite-homozygote-fertility-shifts-the-zygote-law.md) for the first mean and the three coordinates of $z$

## Sources

The decline formula and numerical examples are derived here using the conventions of the fertility-weighted zygote law.

- For context on a fall in mean fertility under random mating only: E. Pollak, *With selection for fecundity the mean fitness does not necessarily increase*, Genetics 90 (1978), 383–389, Abstract (not read; unverified).
