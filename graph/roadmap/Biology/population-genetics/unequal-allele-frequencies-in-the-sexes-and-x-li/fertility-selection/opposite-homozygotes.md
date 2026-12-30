# Opposite homozygotes, Hardy–Weinberg proportions and a fall in mean fertility

In the [fertility-selection model](zygote-law.md), take the same genotype distribution $x$
in both sexes. In the order $(AA,Aa,aa)$, start at $x=H(1/2)=(1/4,1/2,1/4)$, where
$H(p)=(p^2,2p(1-p),(1-p)^2)$ denotes Hardy–Weinberg proportions at allele frequency $p$.
Let $r,s$ be distinct nonnegative real numbers. Set $f(AA,aa)=f(aa,AA)=r$ and give every
other mating fertility $s$. Use the zygote law $z$ as the next adult distribution in each
sex, with the same fertility matrix $f$.

This $f$ is not of the form $f(i,j)=a(i)b(j)$ for nonnegative functions $a,b$ on the three
genotypes. With $D=r+7s$, the initial mean fertility and the zygote law are

$$\bar f(x,x)=\frac{D}{8},\qquad z=\left(\frac{2s}{D},\frac{r+3s}{D},\frac{2s}{D}\right).$$

The law $z$ differs from $H(p)$ for every $0\le p\le 1$, and mean fertility falls by

$$\bar f(x,x)-\bar f(z,z)=\frac{(r-s)^2(r+15s)}{8D^2}>0.$$

- With $r=1$ and $s=0$, the initial mean fertility is $1/8$ and $z=(0,1,0)$. The heterozygote
  frequency is $1$, above the Hardy–Weinberg maximum of $1/2$. The next mean fertility is
  zero, so no further zygote law is defined.
- With $r=9$ and $s=1$, all fertilities are positive, $z=(1/8,3/4,1/8)$ and mean fertility
  falls from $2$ to $5/4$.

## Depends on

- [The fertility-weighted zygote law](zygote-law.md)
- [Hardy–Weinberg frequency of the AA homozygote](../../hardy-weinberg-law/offspring-true-true.md)
- [Hardy–Weinberg frequency of the heterozygote](../../hardy-weinberg-law/offspring-heterozygote.md)
- [Hardy–Weinberg frequency of the aa homozygote](../../hardy-weinberg-law/offspring-false-false.md)

## Expansion

Separate the departure from Hardy–Weinberg proportions for nonmultiplicative fertility from
the exact loss of mean fertility, including the cases of zero and strictly positive next mean.

## Sources

The [fertility-weighted zygote law](zygote-law.md) supplies the model and conventions. The
two-rate result and its exact values are derived here.
