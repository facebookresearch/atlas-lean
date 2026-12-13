# Rooted circuit generating function

Let $R$ be a commutative ring, let $k$ be a natural number, and let $G$ be an arbitrary weighted adjacency matrix on the finite vertex set $V=\{0,\ldots,k-1\}$; loops are permitted and absent edges have weight zero. Let $F_{ij}(z)$ be the formal length series of all ordered walks from $i$ to $j$, including walks of length zero, each weighted by the product of its step weights. Put $C_G(z)=\operatorname{tr}(F(z))-k$ and $D(z)=\det(I-zG)$.

Then $D(0)=1$ and $C_G(0)=0$. For every $n\ge1$,
$$[z^n]C_G(z)=\sum_{f:\{0,\ldots,n-1\}\to V}\prod_{j=0}^{n-1}G_{f(j),f(j+1)},$$
where $j+1$ is read modulo $n$. Count positive-length closed walks with a chosen starting vertex and an ordered sequence of steps, without identifying rotations. Give a walk the product of its step weights. Summing over all starting vertices gives the formal length series

$$C_G(z)=\operatorname{tr}((I-zG)^{-1})-k=-z\frac{D'(z)}{D(z)}.$$

All series and identities are in $R[[z]]$, $D'$ is the formal derivative, and division by $D$ means multiplication by its formal inverse with unit constant coefficient.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, rooted circuit convention, printed p. 336; Proposition V.6(ii), (81)–(83), printed pp. 337–338](https://ac.cs.princeton.edu/home/AC.pdf).
