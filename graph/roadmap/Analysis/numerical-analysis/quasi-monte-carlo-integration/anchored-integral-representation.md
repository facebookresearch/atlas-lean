# Integral representation anchored at the upper corner

Let $d\ge1$ be an integer. Suppose $f:[0,1]^d\to\mathbb R$ is continuous, and that for every nonempty $u\subseteq\{1,\ldots,d\}$ the iterated partial derivative obtained by differentiating once in each coordinate of $u$, in increasing order, exists and is continuous on the cube. Use one-sided derivatives at coordinate endpoints. For $y_u=(y_j)_{j\in u}\in[0,1]^u$, let $h_u(y_u)$ be this derivative evaluated with coordinate $j$ set to $y_j$ for $j\in u$ and to $1$ otherwise. Then for every $x=(x_1,\ldots,x_d)\in[0,1]^d$,

$$f(x)=f(\mathbf 1)+\sum_{\varnothing\ne u\subseteq\{1,\ldots,d\}}(-1)^{|u|}\int_{[0,1]^u}h_u(y_u)\prod_{j\in u}\mathbf 1_{[0,y_j]}(x_j)\,dy_u.$$

Here $\mathbf 1=(1,\ldots,1)$, $\mathbf 1_{[0,y_j]}(x_j)$ is $1$ when $x_j\le y_j$ and $0$ otherwise, and $dy_u$ is product Lebesgue measure over the coordinates in $u$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, "High-dimensional integration: the quasi-Monte Carlo way", Acta Numerica 22 (2013), 133–288, doi:10.1017/S0962492913000044, §3.1, equation (3.1), p. 164, and §3.2, Example 3.3, displayed representation following (3.8), p. 168.
