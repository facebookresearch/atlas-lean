# Rooted circuit generating function

Let $R$ be a commutative ring, let $k$ be a natural number, and let $G$ be a $k\times k$ matrix over $R$, read as a weighted adjacency matrix on the vertex set $V=\{0,\ldots,k-1\}$; loops are permitted and an absent edge has weight $0$. Let $F_{ij}(z)$ be the formal power series in $z$ whose coefficient of $z^m$ is the sum, over the walks of length $m$ from $i$ to $j$ (length $0$ included), of the product of the step weights. Put $C_G(z)=\operatorname{tr}(F(z))-k$ and $D(z)=\det(I-zG)$. Then:

- $D(0)=1$ and $C_G(0)=0$;
- for every $n\ge0$, the coefficient of $z^{n+1}$ in $C_G$ is $\sum_{f}\prod_{j=0}^{n}G_{f(j),f(j+1)}$, where $f$ ranges over the maps $\{0,\ldots,n\}\to V$ and $j+1$ is read modulo $n+1$; this counts closed walks of length $n+1$ with a chosen starting vertex and an ordered sequence of steps, rotations not identified;
- as formal power series,

$$C_G(z)=\operatorname{tr}((I-zG)^{-1})-k=-z\,D'(z)\,D(z)^{-1},$$

where $D'$ is the formal derivative and $D(z)^{-1}$ is the formal inverse of $D$, the power series with $D(z)\,D(z)^{-1}=1$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, rooted circuit convention, printed p. 336; Proposition V.6(ii), (81)–(83), printed pp. 337–338](https://ac.cs.princeton.edu/home/AC.pdf).
