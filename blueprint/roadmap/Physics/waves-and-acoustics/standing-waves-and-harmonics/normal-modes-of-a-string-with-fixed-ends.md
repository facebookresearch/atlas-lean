# Normal modes of a string with fixed ends

On $[0,L]$ with fixed ends, the wave equation $u_{tt} = c^2u_{xx}$ has the standing-wave modes $\sin(n\pi x/L)\cos(\omega_nt+\varphi_n)$ with $\omega_n = n\pi c/L$, and every classical solution with suitably regular initial data is their superposition.

Let $c,L>0$. **Modes.** A product solution $u = X(x)T(t)\not\equiv0$ of $u_{tt} = c^2u_{xx}$ with $u(0,t) = u(L,t) = 0$ has $X(x) = \sin(n\pi x/L)$ up to a factor, for some integer $n\ge1$, and $T'' = -\omega_n^2T$.

**Superposition.** Let $f\in C^2[0,L]$ with $f(0) = f(L) = f''(0) = f''(L) = 0$ and $g\in C^1[0,L]$ with $g(0) = g(L) = 0$. With sine coefficients $a_n = \tfrac2L\int_0^Lf(x)\sin(n\pi x/L)\,dx$ and $b_n$ likewise for $g$, the series

$$u(x,t) = \sum_{n\ge1}\left(a_n\cos\omega_nt + \frac{b_n}{\omega_n}\sin\omega_nt\right)\sin\frac{n\pi x}{L}$$

converges uniformly, is the unique $C^2$ solution with $u(x,0) = f$, $u_t(x,0) = g$ and fixed ends, and equals d'Alembert's formula with the odd $2L$-periodic extensions of $f$ and $g$. Its energy $\tfrac12\int_0^L(u_t^2+c^2u_x^2)\,dx = \tfrac L4\sum_n(b_n^2+\omega_n^2a_n^2)$ is constant.

## Depends on

None.

## Proof depends on

- [The travelling wave solves the wave equation](../travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md)

## Expansion

Separation gives $X''/X = T''/(c^2T)$, a constant, and the boundary conditions leave the Dirichlet eigenfunctions. The odd periodic extensions are $C^2$ and $C^1$ under the stated end conditions, so d'Alembert's sum of travelling waves is a $C^2$ solution; its sine expansion is the series. Uniqueness follows from conservation of energy for the difference of two solutions. Reflection at a fixed end is the method of images built into the odd extension.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 49-1 and 49-2: [Chapter 49](https://www.feynmanlectures.caltech.edu/I_49.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 50-2: [Chapter 50](https://www.feynmanlectures.caltech.edu/I_50.html).
