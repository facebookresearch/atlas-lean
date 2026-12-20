# Counting d-distinct partitions by largest part and length

Let $d, a, k > 0$ and $m \ge 0$ be natural numbers (dropping $m > 0$ and $a \le d + 1$ is derived here), and write $h_d^{(a)}(m, k)$ for the number of partitions into
$d$-distinct parts, all at least $a$, with largest part $m$ and $k$ parts. Then
$h_d^{(a)}(m, k) \ne 0$ if and only if $m \ge a + d(k - 1)$, and in that case
$h_d^{(a)}(m, k) = \binom{m - a - (d - 1)(k - 1)}{k - 1}$.

## Sources

- Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102, Lemma 1.

The source assumes $m \ge 1$ and $a \le d + 1$; the extension to $m = 0$ and arbitrary $a \ge 1$ is derived here.
