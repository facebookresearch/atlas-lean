# Averages over shrinking intervals converge uniformly

Let $a\le b$ and let
$h:[a,b]\to\mathbb R$ be continuous. Extend it to $f:\mathbb R\to\mathbb R$ by $f=h$ on
$[a,b]$, $f(x)=h(a)$ for $x\lt a$ and $f(x)=h(b)$ for $x>b$. Then $f$ is continuous, and the
functions $f_n(x)=\frac n2\int_{x-1/n}^{x+1/n}f$ converge to $h$ uniformly on $[a,b]$.

## Sources

- Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.11, p. 233, https://www.jirka.org/ra/. The singleton case $a=b$ is included here.
