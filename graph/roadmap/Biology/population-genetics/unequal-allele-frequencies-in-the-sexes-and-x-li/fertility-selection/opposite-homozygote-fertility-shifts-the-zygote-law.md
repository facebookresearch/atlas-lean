# Opposite-homozygote fertility shifts the zygote law

At one autosomal locus with two alleles, list the unordered genotypes as $(AA,Aa,aa)$. Write
$H(p)=(p^2,2p(1-p),(1-p)^2)$ for Hardy–Weinberg proportions at allele frequency $p\in[0,1]$.
Let both sexes have adult distribution $x=H(1/2)=(1/4,1/2,1/4)$.

Parents encounter each other independently with law $x$. Let $r,s$ be distinct nonnegative
real numbers. Give the two ordered pairs of opposite homozygotes fertility
$f(AA,aa)=f(aa,AA)=r$ and every other pair fertility $s$. Write $\bar f(x,x)$ for the mean
fertility and $z$ for the zygote distribution obtained by weighting each pair's Mendelian
offspring law by its encounter probability times its fertility and normalizing by the mean.

The matrix $f$ cannot be written as $f(i,j)=a(i)b(j)$ for nonnegative functions $a,b$ on
the genotypes. With $D=r+7s$, the mean and the resulting law are

$$
\bar f(x,x)=\frac{D}{8}>0,\qquad
z=\left(\frac{2s}{D},\frac{r+3s}{D},\frac{2s}{D}\right).
$$

For every $p\in[0,1]$, $z\ne H(p)$. This includes the cases in which one fertility is zero.

## Depends on

- [The fertility-weighted zygote law](zygote-law.md) for the mean and the normalized mixture
- The unweighted Hardy–Weinberg frequencies of [the $AA$ homozygote](../../hardy-weinberg-law/offspring-true-true.md), [the heterozygote](../../hardy-weinberg-law/offspring-heterozygote.md) and [the $aa$ homozygote](../../hardy-weinberg-law/offspring-false-false.md). The middle frequency combines the two allele orders.

## Proof depends on

- [Mendel's law of segregation](../../hardy-weinberg-law/transmit.md) for each parent and [independent union of the two gametes](../bind-map-prod-mk-apply.md) within a mating

## Sources

The two-rate result is derived here using the conventions of the fertility-weighted zygote law.

- For context on a fall in mean fertility under random mating only: E. Pollak, *With selection for fecundity the mean fitness does not necessarily increase*, Genetics 90 (1978), 383–389, Abstract (not read; unverified).
