# Kempner convergence for an omitted digit block

Fix a nonempty finite word $w$ in the decimal digits $0,\ldots,9$. Let
$A_w$ be the positive integers whose usual decimal expansion, with no
leading zeroes, contains no contiguous occurrence of $w$. Then

$$
\sum_{n\in A_w}\frac1n<\infty.
$$

Occurrences are forbidden at every position, not merely at aligned block
boundaries. Words starting with zero and words with overlapping possible
occurrences are included. The one-digit case $w=9$ is the classical
Kempner series; the block formulation also covers, for example, omission
of $42$.

## Depends on

The decimal-word avoidance set is defined above.

## Proof depends on

The digit-counting and geometric majorant are specified under Expansion.

## Expansion

For $\ell=|w|$, partition the decimal digits into disjoint full blocks of
length $\ell$, keeping the shorter leading block separate. Avoidance at
all positions implies avoidance in these blocks, each with at most
$10^\ell-1$ choices. Bound the reciprocal sum in each digit-length band and
sum the resulting geometric majorant. Preserve the leading-zero
convention when $w$ starts with zero; aligned avoidance is only a superset,
not an equivalent condition.

## Sources

- A. J. Kempner, *A Curious Convergent Series*, American Mathematical Monthly
  21 (1914), 48–50.
- Thomas Schmelzer and Robert Baillie, *Summing a Curious, Slowly Convergent
  Series*, American Mathematical Monthly 115 (2008), 525–540,
  <https://doi.org/10.1080/00029890.2008.11920559>.
- *Kempner series*, Convergence (omitted-string argument):
  <https://en.wikipedia.org/wiki/Kempner_series#Convergence>.
