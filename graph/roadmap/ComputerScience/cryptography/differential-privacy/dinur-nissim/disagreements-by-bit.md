# Disagreements by bit value for two consistent databases

Let $n$ be a natural number, $d,c \in \{0,1\}^n$ and $E \ge 0$ a real number. Suppose the same table of real answers to all subset-sum queries has distortion at most $E$ on $d$ and at most $E$ on $c$. Then for each $b \in \{0,1\}$,

$$
\bigl|\{i \in \{0,\ldots,n-1\} : d_i = b,\ c_i \ne b\}\bigr| \le 2E.
$$

The index set is empty for $n=0$.

## Depends on

- [Binary word](../word.md)
- [Subset-sum query](../subset-sum-query.md)
- [Distortion](../has-distortion.md)

## Proof depends on

The triangle inequality for the absolute value on the real numbers.

## Sources

- C. Dwork and A. Roth, [*The Algorithmic Foundations of Differential Privacy*](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf), Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, §8.1, pp. 159–160, proof of Theorem 8.1 (the two bounds on the sets of zeros and ones).
