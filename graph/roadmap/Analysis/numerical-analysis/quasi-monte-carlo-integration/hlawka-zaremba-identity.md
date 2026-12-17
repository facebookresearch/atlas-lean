# Hlawka–Zaremba identity

Let $d,n\ge1$ be integers and let $x_1,\ldots,x_n\in[0,1]^d$, where $x_{i,j}$ is coordinate $j$ of $x_i$. Let $f:[0,1]^d\to\mathbb R$ be continuous. For each nonempty $u\subseteq\{1,\ldots,d\}$, assume that differentiating $f$ once in each coordinate of $u$, in increasing order, gives a continuous derivative on the cube, using one-sided derivatives at coordinate endpoints. For $y_u=(y_j)_{j\in u}\in[0,1]^u$, write $h_u(y_u)$ for this derivative evaluated with coordinates outside $u$ fixed at $1$. Define the signed local discrepancy of the projected points by

$$\Delta_u(y_u)=\frac1n\#\{i\in\{1,\ldots,n\}:x_{i,j}\le y_j\text{ for all }j\in u\}-\prod_{j\in u}y_j.$$

Counting by index and using Lebesgue measure in each integral, one has

$$\frac1n\sum_{i=1}^n f(x_i)-\int_{[0,1]^d}f(x)\,dx=\sum_{\varnothing\ne u\subseteq\{1,\ldots,d\}}(-1)^{|u|}\int_{[0,1]^u}h_u(y_u)\Delta_u(y_u)\,dy_u.$$

The counts use closed boxes in the coordinates in $u$.

## Depends on

None.

## Proof depends on

- [Integral representation anchored at the upper corner](anchored-integral-representation.md)

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, "High-dimensional integration: the quasi-Monte Carlo way", Acta Numerica 22 (2013), 133–288, doi:10.1017/S0962492913000044, §3.5, local discrepancy and the displayed Hlawka–Zaremba identity preceding Theorem 3.9, p. 175.
