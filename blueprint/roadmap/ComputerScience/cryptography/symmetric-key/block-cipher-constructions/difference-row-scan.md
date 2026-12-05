# Counting one difference row by a table scan

Given a complete binary lookup table and one input difference, the scan returns a natural-number histogram indexed by output differences. It uses each input as the first member of an ordered pair, even when another iteration uses the reversed pair.

Let $n,m\ge1$, $N=2^n$, $M=2^m$. Identify words with integers $0,\ldots,2^j-1$ using bit $i$ of weight $2^i$. The input is a table $s[0],\ldots,s[N-1]$ of $m$-bit words and any $n$-bit word $a$. Write $\oplus$ for bitwise XOR at the indicated width. Initialize $H_0[b]=0$ for every $0\le b\lt M$. For $0\le i\lt N$, set $z=s[i]\oplus s[i\oplus a]$ and update

$$
H_{i+1}[b]=H_i[b]+\mathbf 1_{\{b=z\}}\quad(0\le b\lt M).
$$

Return $H_N$, without dividing by $N$. In an array implementation only the indicated counter changes. It makes $N$ increments and, if the two displayed reads are performed at every iteration, $2N$ reads of the input table. This counts table operations, not bit operations; initialization is separate. The row $a=0$ is a legal input.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Howard Heys, “A Tutorial on Linear and Differential Cryptanalysis”](https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf), §4.2, Table 7 and the construction by enumerating input pairs.
