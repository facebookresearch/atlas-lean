# One-dimensional quadrature error identity

Let $n\ge 1$ be an integer and let $x_1,\ldots,x_n\in[0,1]$, with repetitions counted by index. Suppose $f:[0,1]\to\mathbb R$ has a derivative $f'$ almost everywhere, that $f'$ is Lebesgue integrable, and that $f(x)=f(1)-\int_x^1 f'(y)\,dy$ for every $x\in[0,1]$. For $y\in[0,1]$ set $\Delta(y)=n^{-1}\#\{i\in\{1,\ldots,n\}:x_i\le y\}-y$. Then

$$\int_0^1 f(x)\,dx-\frac1n\sum_{i=1}^n f(x_i)=\int_0^1\Delta(y)f'(y)\,dy.$$

The integrals are with respect to Lebesgue measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, "High-dimensional integration: the quasi-Monte Carlo way", Acta Numerica 22 (2013), 133–288, doi:10.1017/S0962492913000044, §3.1, equations (3.1)–(3.3), pp. 164–165.
