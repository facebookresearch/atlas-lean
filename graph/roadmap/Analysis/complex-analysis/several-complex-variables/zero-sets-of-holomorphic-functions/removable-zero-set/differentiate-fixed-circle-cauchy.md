# Differentiating a fixed-circle Cauchy integral

Let $n\ge 1$ be an integer and let $\epsilon,r>0$. Set $B=\{s\in\mathbb C^{n-1}:\|s\|<\epsilon\}$, using the Euclidean norm and the convention $\mathbb C^0=\{0\}$ with $\|0\|=0$. Let $V\subseteq\mathbb C^{n-1}\times\mathbb C$ be open and contain $B\times\{\xi\in\mathbb C:|\xi|=r\}$. Let $f:V\to\mathbb C$ be holomorphic, meaning complex Fréchet differentiable at every point. For $s\in B$ and $|w|<r$, define

$$F(s,w)=\frac{1}{2\pi i}\int_{|\xi|=r}\frac{f(s,\xi)}{\xi-w}\,d\xi,$$

where the contour is parametrized by $\xi=r e^{it}$ for $0\le t\le 2\pi$. Then $F$ is jointly holomorphic on $B\times\{w\in\mathbb C:|w|<r\}$, with complex Fréchet derivative

$$DF(s,w)[h,k]=\frac{1}{2\pi i}\int_{|\xi|=r}\left(\frac{Df(s,\xi)[h,0]}{\xi-w}+\frac{k f(s,\xi)}{(\xi-w)^2}\right)\,d\xi$$

for every $h\in\mathbb C^{n-1}$ and $k\in\mathbb C$, where $Df$ denotes the complex Fréchet derivative of $f$.

## Depends on

- [Curve Integral circle Path](../../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, Tasty Bits of Several Complex Variables, v4.5 (December 9, 2026), §1.6, proof of Theorem 1.6.1, p. 41. https://www.jirka.org/scv/scv.pdf
