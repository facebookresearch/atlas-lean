# Counting one difference row by a table scan

Given a complete binary lookup table and an input difference, the scan returns a natural-number histogram indexed by output differences. It visits every possible first input, including the second member of a pair when its own turn comes.

Let $n,m\ge1$, $N=2^n$ and $M=2^m$. Index a $j$-bit word by its integer in $\{0,\ldots,2^j-1\}$, with bit $k$ of weight $2^k$. The input is a table $s[0],\ldots,s[N-1]$ of $m$-bit words and any $n$-bit word $a$. Write $\oplus$ for XOR at the indicated width. Initialize a counter $H[b]=0$ for every $0\le b\lt M$. For each first input $i=0,\ldots,N-1$, increment the bin $s[i]\oplus s[i\oplus a]$. Return $H$ without dividing by $N$. Its contract is the full difference row:

$$
H[b]=\#\{i:0\le i\lt N,\ s[i]\oplus s[i\oplus a]=b\}\qquad(0\le b\lt M).
$$

The input difference zero is legal. The entries are counts, rather than counts divided by the number of inputs.

## Depends on

- [Differential transition probability and differential characteristics](../neural-differential-cryptanalysis/differential-transition-probability.md)

## Proof depends on

None.

## Sources

- [Howard Heys, “A Tutorial on Linear and Differential Cryptanalysis”](https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf), §4.2, Tables 6–7 (enumeration over every first input and tabulation by output difference).
- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §3.4.1 (differential-table entries for maps from $n$ bits to $m$ bits).
