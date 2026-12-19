# Permutations avoiding a board

Let $B$ be a board on $n$ rows and $n$ columns, and let
$r_k$ count the placements of $k$ rooks on $B$ with no repeated row or column. The number $N_0$
of permutations $w$ with $(i,w(i))\notin B$ for every $i$ satisfies
$N_0=\sum_{k=0}^n(-1)^k r_k (n-k)!$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., [Theorem 2.3.1, (2.23), p. 231](https://math.mit.edu/~rstan/ec/ec1.pdf#page=231).
