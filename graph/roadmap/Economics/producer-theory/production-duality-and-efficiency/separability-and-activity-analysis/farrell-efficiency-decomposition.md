# Farrell cost efficiency decomposition

Cost efficiency, minimal cost over actual cost, factors into radial technical efficiency, the reciprocal of the input distance function, times allocative efficiency, and both factors lie between zero and one.

**Setting.** Fix $y\neq 0$ and an input requirement set $L(y)\subseteq\mathbb{R}^n_+$ that is nonempty, closed, freely disposable and does not contain $0$. Let $w\in\mathbb{R}^n_{++}$, $C(w,y)=\min\{w\cdot z:z\in L(y)\}>0$, and $x\in L(y)$. Let $D_i(y,x)$ be the input distance function.

**Theorem (Farrell 1957).** Define $TE=1/D_i(y,x)$, $CE=C(w,y)/(w\cdot x)$ and $AE=CE/TE$. Then

$$
CE=TE\times AE,\qquad 0<TE\le 1,\qquad 0<AE\le 1.
$$

**Proof.** Since $x\in L(y)$ and $0\notin L(y)$ is closed, $D_i(y,x)\in[1,\infty)$ and is attained, so $TE\in(0,1]$ and $x/D_i(y,x)\in L(y)$. Hence

$$
C(w,y)\le\frac{w\cdot x}{D_i(y,x)},
$$

which is $AE\le 1$; positivity follows from $C>0$.

## Depends on

- [Shephard input and output distance functions](../production-and-profit-duality/shephard-distance-functions.md)

## Proof depends on

- [Shephard input and output distance functions](../production-and-profit-duality/shephard-distance-functions.md)

## Sources

- Farrell (1957), The measurement of productive efficiency, Journal of the Royal Statistical Society Series A 120(3), 253-290: [doi:10.2307/2343100](https://doi.org/10.2307/2343100)
