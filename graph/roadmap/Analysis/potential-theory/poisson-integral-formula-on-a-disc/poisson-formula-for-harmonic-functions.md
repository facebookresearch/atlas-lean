# Poisson integral formula for a harmonic function on a disc

Let $U\subseteq\mathbb C$ be open and let $u:U\to\mathbb R$ be harmonic. Suppose the closed disc of center $c$ and radius $R>0$ lies in $U$. At an interior point $w=c+r e^{i\theta}$, $0\le r<R$, the boundary values recover $u(w)$ by

$$u(w)=\int_{-\pi}^{\pi}u(c+Re^{it})\,P_{r/R}(\theta-t)\,dt,\qquad P_s(v)=\frac{1}{2\pi}\frac{1-s^2}{1+s^2-2s\cos v}.$$

Here the factor $1/(2\pi)$ belongs to the kernel and the integral is with respect to the angle.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=175), version 1.10 (November 5, 2026), §7.2, representation of a given harmonic function following Corollary 7.2.4, pp. 174–175; the kernel and Dirichlet uniqueness are on p. 171.
- [Pinned Mathlib statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/Poisson.lean#L92), the circle average for a function harmonic on a neighborhood of the closed disc.

## Related topics

- [Poisson Integral](poisson-integral.md)
- [Dirichlet problem on a disc](dirichlet-problem-poisson-extension.md): starts with boundary data and constructs a harmonic extension.
