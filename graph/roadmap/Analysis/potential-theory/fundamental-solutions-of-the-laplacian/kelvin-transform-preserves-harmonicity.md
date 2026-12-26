# The Kelvin transform preserves harmonicity

Let $E$ be a real inner product space of finite dimension $n$, let $F$ be a real normed space, and let $\iota : E \to E$ be the inversion in the unit sphere centred at $0$: $\iota(x) = \|x\|^{-2} x$ for $x \neq 0$, and $\iota(0) = 0$. For $f : E \to F$, the Kelvin transform of $f$ is the function

$$K f(x) = \|x\|^{2 - n} f(\iota(x)),$$

where the exponent $2 - n$ is an integer; in particular $K f(0) = f(0)$ when $n = 2$ and $K f(0) = 0$ otherwise. A function is harmonic at a point when it is twice continuously differentiable there and its Laplacian, the sum of its second directional derivatives over an orthonormal basis, vanishes on a neighbourhood of the point.

If $f$ is harmonic at every point of a set $U \subseteq E$, then $K f$ is harmonic at every point $x \neq 0$ with $\iota(x) \in U$. The set $U$ need not be open and may contain $0$.

## Sources

- S. Axler, P. Bourdon and W. Ramey, [*Harmonic Function Theory*, 2nd ed., Ch. 4](https://axler.net/HFT.pdf#page=68), Prop. 4.6 (the Laplacian of the Kelvin transform) and Thm. 4.7, for functions on open subsets of $\mathbb{R}^n \setminus \{0\}$.
