# Odd partitions with a fixed hook in a given column arising from an odd part

Let $n$, $m$
and $k$ be natural numbers with $1 \le m \le k$ and $k$ odd, and let $h$ be an integer with
$h + m \le k$. Count the partitions $\lambda$ of $n$ into odd parts that have an $h$-fixed hook in
column $m$ at some row $s$ with $\lambda_s = k$. Write $(q^2;q^2)_j = \prod_{i\lt j} (1 - q^{2i+2})$
and $(q;q^2)_j = \prod_{i\lt j} (1 - q^{2i+1})$, write $\binom{a}{b}_{q^2}$ for the Gaussian binomial
coefficient in $q^2$, and put $s_t = k - h - m + 1 + t$ for $t \ge 0$. If $m$ is odd, the count is
the coefficient of $q^n$ in

$$\sum_{t=0}^{n} \frac{q^{s_t(k+m)+m(m+h-k-1)}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{(m-1)/2}}
\binom{t+(k-m)/2}{t}_{q^2},$$

and if $m$ is even, it is the coefficient of $q^n$ in

$$\sum_{t=0}^{n} \frac{q^{s_t(k+m+1)+(m+1)(h-k)+m^2-1}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{m/2}}
\binom{t+(k-m-1)/2}{t}_{q^2}.$$

## Remarks

**The source's version.** Theorem 8 of Cuthbertson (p. 5) gives, as a generating function, the count of odd partitions of $n$ in which some part of size $k \ge m$ produces an $h$-fixed hook lying in column $m$: when $m$ is odd the series is

$$\sum_{s=k-h-m+1}^{\infty}\frac{q^{s(k+m)+m(m+h-k-1)}}{(q^{2};q^{2})_{s-1}(q;q^{2})_{(m-1)/2}}\binom{s+h-k+(k-m)/2}{s+h-k}_{q^{2}}$$

and when $m$ is even it is

$$\sum_{s=k-h-m+1}^{\infty}\frac{q^{s(k+m+1)+m(h-k+m)+h-k+1}}{(q^{2};q^{2})_{s-1}(q;q^{2})_{m/2}}\binom{s+h-k+(k-m-1)/2}{s+h-k}_{q^{2}}$$

The proof (p. 5) starts from $m = 1$, for which the series reads

$$\sum_{s=k-h}^{\infty}\frac{q^{k(s-1)+h+s}}{(q^{2};q^{2})_{s-1}}\binom{s+h-k+(k-1)/2}{s+h-k}_{q^{2}}.$$

For general odd $m$ it inserts $m-1$ new columns on the partition's left side, every one at least $2s+h-k$ long and with only odd parts beneath the fixed hook; they contribute the factor $q^{(m-1)(2s+h-k)}/(q;q^{2})_{m-2}$, giving

$$\sum_{s=k-h}^{\infty}\frac{q^{(m-1)(2s+h-k)+k(s-1)+h+s}}{(q^{2};q^{2})_{s-1}(q;q^{2})_{(m-1)/2}}\binom{s+h-k+(k-1)/2}{s+h-k}_{q^{2}}.$$

Since those parts now have size $k+m-1$, re-indexing with $k+m-1$ put in place of $k$ and tidying the exponent yields the odd-$m$ series of the theorem.

## Sources

- Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25 (2025), Article A28, Theorem 8 (p. 5) and its proof (pp. 5–6), <https://math.colgate.edu/~integers/z28/z28.pdf>.
