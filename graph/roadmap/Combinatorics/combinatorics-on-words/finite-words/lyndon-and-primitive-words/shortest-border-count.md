# Counting words by shortest border

Let $q,n,k$ be natural numbers with $1 \le k < n$. Use the alphabet of integers $i$ with
$0 \le i < q$, which is empty when $q=0$. A [border](is-word-border.md) is a nonempty
proper prefix that is also a suffix. Let $U_q(k)$ count the words of length $k$ with no
border.

The number of words of length $n$ whose shortest border has length $k$ is

$$
\begin{cases}
U_q(k)\,q^{n-2k} & \text{if } 2k \le n, \\
0 & \text{if } 2k > n.
\end{cases}
$$

Here $q^0=1$ even when $q=0$.

## Sources

- P. T. Nielsen, *A note on bifix-free sequences*, IEEE Transactions on Information
  Theory 19 (1973), 704–706 (not read; unverified).
