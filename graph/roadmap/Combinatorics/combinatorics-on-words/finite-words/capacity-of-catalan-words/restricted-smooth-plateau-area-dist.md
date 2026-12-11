# Area polynomial of restricted smooth words between two top letters

For natural numbers
$m$ and $j$, let $\mathcal{T}^*_{m,j}$ be the set of words $w = w_1 \cdots w_m$ over
$\{1, \dots, j\}$ with $w_1 = w_m = j$, $w_{k+1} \le w_k + 1$ and $w_k \le w_{k+1} + 1$ for
$1 \le k < m$, and no two adjacent letters both equal to $1$ (so $\mathcal{T}^*_{0,j}$ is empty).
Then $t^*(m, j; q)$ is the polynomial $\sum_{w \in \mathcal{T}^*_{m,j}} q^{w_1 + \cdots + w_m}$ in
$\mathbb{Z}[q]$.

## Sources

- Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of $t^*(m, j; q)$. See [§3, p. 18](https://math.colgate.edu/~integers/z5/z5.pdf#page=18) for the unrestricted word class and its area statistic, and [§4, p. 25](https://math.colgate.edu/~integers/z5/z5.pdf#page=25) for the restriction excluding adjacent ones.
