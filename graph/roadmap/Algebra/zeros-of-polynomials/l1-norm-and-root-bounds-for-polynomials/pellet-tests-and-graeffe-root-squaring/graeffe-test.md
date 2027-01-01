# Pellet’s test after shifting and squaring the roots

Let $F(X)=\sum_{j=0}^{n}a_jX^j\in\mathbb C[X]$ have degree $n\ge2$ and satisfy $1/4<|a_n|\le1$. Let $m\in\mathbb C$, let $r>0$ be real, and let $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Fix an integer $k$ with $0\le k\le n$ and a real parameter $K$ with $1\le K\le3/2$.

Set $H(X)=F(m+rX)$. Starting at $H^{[0]}=H$, apply the Graeffe transform $N(n)$ times, where

$$N(n)=\left\lceil\log_2(1+\log_2 n)\right\rceil+5.$$

Write $H^{[N(n)]}(X)=\sum_{j=0}^{n}b_jX^j$. The exact Graeffe–Pellet test $T_k^G(\Delta,K,F)$ is the Pellet test at index $k$ on the open unit disk for this final polynomial. It returns true exactly when

$$|b_k|>K\sum_{\substack{0\le j\le n\\j\ne k}}|b_j|.$$

It returns false otherwise, including at equality. The same comparison applies at $k=0$ and at $k=n$. A false result reports failure of the comparison, not a root count.

## Depends on

- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [The Graeffe iteration budget](graeffe-iteration-budget.md)
- [The strict coefficient test on a disk](coefficient-test.md)

## Remarks

The normalization is a condition on $F$, not on $H$ or on the iterates. The leading coefficient of $H$ is $a_nr^n$, and Algorithm 2 applies the first Graeffe step to $H$ without renormalizing it. If $\lambda\ne0$ is a complex scalar and $\lambda F$ also satisfies the input normalization, replacing $F$ by $\lambda F$ does not change the result: [the scalar law for Graeffe iterates](graeffe-iterates-under-scaling.md) multiplies both sides of the comparison by the same positive factor. The [integer cutoff for the iteration budget](graeffe-budget-integer-cutoff.md) gives a way to determine the number of steps without evaluating logarithms.

The cited text is the arXiv preprint (version 4).

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, equation (1), p. 4 (input normalization); §2, p. 11 (disk and substitution); §3.2, Algorithm 1 and equation (6), p. 14, and Algorithm 2, p. 15 (iteration and exact test); §3.3, p. 16 (strict comparison).
