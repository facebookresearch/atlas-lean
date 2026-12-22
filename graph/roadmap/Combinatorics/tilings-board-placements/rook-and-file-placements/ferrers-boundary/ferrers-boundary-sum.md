# Ferrers Boundary sum

Let $c_i$ be weakly increasing for $0 \le i < n$ with $c_i \le n$, and let
$a_l = \#\{i < n : c_i \le l\}$. The horizontal rank at column $i$ is $i - c_i$ and the vertical
rank at level $l$ is $a_l - l - 1$, both computed in $\mathbb{Z}$.
For every $f : \mathbb{Z} \to \mathbb{Z}$,

$$
\sum_{i\lt n} f(i - c_i) = \sum_{l\lt n} f(a_l - l - 1).
$$
