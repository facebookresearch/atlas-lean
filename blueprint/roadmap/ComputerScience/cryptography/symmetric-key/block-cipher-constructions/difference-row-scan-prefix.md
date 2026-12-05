# Prefix counts in a difference-row scan

The counter at an intermediate step counts just the inputs already visited, not all pairs with both members in the visited prefix.

For every $n,m\ge1$, input table $s$, input difference $a$, output bin $b$ and prefix length $0\le j\le 2^n$ in the row scan,

$$
H_j[b]=\#\{i\in\{0,\ldots,j-1\}:s[i]\oplus s[i\oplus a]=b\}.
$$

Use the empty set for $j=0$; the partner $i\oplus a$ need not be less than $j$. At $j=2^n$ the right side is the full difference count. For $s=(0,1)$, $a=1$, the bin $b=1$ has successive counts $0,1,2$: unordered-pair counting has a different specification.

## Depends on

- [Counting one difference row by a table scan](difference-row-scan.md)
- [Differential transition probability and differential characteristics](../neural-differential-cryptanalysis/differential-transition-probability.md)

## Proof depends on

- [Counting one difference row by a table scan](difference-row-scan.md)
- [Differential transition probability and differential characteristics](../neural-differential-cryptanalysis/differential-transition-probability.md)

## Sources

- [Howard Heys, “A Tutorial on Linear and Differential Cryptanalysis”](https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf), §4.2, Table 7 (counts over ordered input pairs); the prefix indexes the first terms of the same enumeration.
