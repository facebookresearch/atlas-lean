# MacNeish's product bound

Let $n\ge 2$ be an integer. For each prime divisor $p$ of $n$, let $e_p$ be the exponent of $p$ in the prime factorization of $n$. Set

$$
m=\min_{p\mid n,\ p\text{ prime}} p^{e_p}.
$$

There exists a family of $m-1$ [mutually orthogonal Latin squares](mutual-orthogonality.md) of order $n$. Each square has rows, columns and symbols indexed by $\{0,\ldots,n-1\}$. Every row and column is a permutation of this set, and superimposing the squares at any two distinct indices gives each ordered pair of symbols exactly once. When $m=2$ the family has one square and the pair condition is vacuous.

## Sources

- H. F. MacNeish, [*Euler Squares*](https://doi.org/10.2307/1967920), Annals of Mathematics 23 (1922), 221–227.
