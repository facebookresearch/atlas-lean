# Divisor sum for selected parts of n-color partitions

For any decidable predicate `P`
on part sizes and every natural number $m$, let $a_P(\lambda)$ be the number of parts of
$\lambda$ whose size satisfies $P$, counted with multiplicity. Then

$$
\sum_{\lambda} a_P(\lambda) = \sum_{j=1}^{m} \Bigl(\sum_{d \mid j,\ P(d)} d\Bigr) C(m-j).
$$

Here $\lambda$ runs over the $n$-color partitions of $m$, and $C(r)$ is the number of
$n$-color partitions of $r$.
