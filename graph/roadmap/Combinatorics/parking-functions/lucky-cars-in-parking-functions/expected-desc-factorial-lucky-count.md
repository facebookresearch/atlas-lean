# Factorial moments of the number of lucky cars

Let $n, \ell \in \mathbb{N}$ (using truncated natural subtraction $0 - 1 = 0$ in the exponent at $n = 0$, so $(n+1)^{n-1} = 1$ counts the unique empty parking function with $P_0(x) = 1$), let
$X(f)$ be the number of lucky cars of a parking function $f$ of length $n$, and let
$P_n(x) = \frac{1}{n+1} \prod_{i=0}^{n-1} \bigl((n+1-i)x + i\bigr) \in \mathbb{Q}[x]$. Then

$$\frac{1}{(n+1)^{n-1}} \sum_f X(f)\bigl(X(f)-1\bigr)\cdots\bigl(X(f)-\ell+1\bigr) =
\frac{P_n^{(\ell)}(1)}{(n+1)^{n-1}},$$

where $f$ runs over the parking functions of length $n$ and $P_n^{(\ell)}$ is the $\ell$-th
derivative of $P_n$. Since there are $(n+1)^{n-1}$ parking functions of length $n$, the left side
is the $\ell$-th falling-factorial moment of $X$ for a uniformly random parking function.

## Sources

- Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky Cars and Lucky Spots in Parking Functions", Journal of Integer Sequences 29 (2026), Article 26.1.1, Proposition 6.

The source assumes $n \ge 1$; the case $n = 0$ (with truncated exponent $0 - 1 = 0$) is derived here.
