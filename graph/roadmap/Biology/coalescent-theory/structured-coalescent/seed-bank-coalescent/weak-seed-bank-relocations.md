# Multinomial relocation counts in the weak seed bank

At step $k\ge 0$ let $X(k)$ be the [configuration](weak-seed-bank-configuration.md)
of the [space-time urn](weak-seed-bank-urn.md) with sample size $1\le n\le N$ and
age probabilities $b_1,\ldots,b_m$. Write $T$ for the first step with only one
ball, taking $T=\infty$ if there is no such step. On $k < T$, let $R_i(k+1)$ count
the balls sent from cell $k$ to cell $k+i$, for $1\le i\le m$. Count every arrival
**before** merging balls, including arrivals at slots already occupied. Write
$R(k+1)$ for this vector.

For each integer $0\le a\le n$ for which $\mathbb P(k < T,\ X_1(k)=a)>0$,

$$
\mathcal L\bigl(R(k+1)\mid k < T,\ X_1(k)=a\bigr)
  =\operatorname{Mult}(a;b_1,\ldots,b_m).
$$

Here $\mathcal L$ denotes the conditional law and $\operatorname{Mult}$ is the
multinomial law of the cell counts of $a$ draws. For $a=0$ the vector is zero.

## Depends on

- [Space-time urn for the weak seed bank](weak-seed-bank-urn.md)
- [Configuration and ancestor count in the weak seed bank](weak-seed-bank-configuration.md)
- [Multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)

## Proof depends on

- [Multinomial law of the histogram of a finite independent sample](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/has-law-fin-histogram.md)

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, *Coalescent Theory for Seed Bank Models*,
  [Journal of Applied Probability 38(2) (2001), 285–300](https://www2.math.uu.se/~ingekaj/papers).
  [Authors' version of 22 September 2000](https://www2.math.uu.se/~ingekaj/preprints/sb.pdf),
  §2, p. 4, unnumbered multinomial display for $R(k+1)$ given $X_1(k)$ and
  stopping convention following the display for $A_N(k)$.
