# Mandatory zero of a continuous Zak transform

Every continuous quasi-periodic function on $\mathbb{R}^2$ obeying the Zak transform boundary conditions must vanish at some point in $[0, 1)^2$, which immediately forbids any window with continuous Zak transform from generating a critical-density Gabor frame $\mathcal{G}(g, 1, 1)$.

Let $F \colon \mathbb{R}^2 \to \mathbb{C}$ be continuous and satisfy the Zak quasi-periodicity relations

$$
F(x + 1, \omega) = e^{2\pi i \omega}\,F(x, \omega), \qquad F(x, \omega + 1) = F(x, \omega)
$$

for all $(x, \omega) \in \mathbb{R}^2$. Then there exists $(x_0, \omega_0) \in [0, 1)^2$ such that $F(x_0, \omega_0) = 0$.

Indeed, if $F$ had no zeros on the compact square $[0, 1]^2$, then $F$ would admit a continuous branch of its argument around the boundary $\partial([0, 1]^2)$, giving zero net winding number; however, the quasi-periodicity identities force the phase change along the horizontal edges to cancel while the vertical edges contribute a net phase change of $2\pi$ (winding number $1$), a contradiction.

In particular, if $g \in L^2(\mathbb{R})$ has a continuous Zak transform $Z g$ on $\mathbb{R}^2$ (for instance whenever $g \in S_0(\mathbb{R})$, or whenever $g$ is continuous and $\sum_{k \in \mathbb{Z}} \sup_{x \in [0, 1]} |g(x - k)| < \infty$), then $\operatorname{ess\,inf}_{[0, 1]^2} |Z g| = 0$, so $\mathcal{G}(g, 1, 1)$ cannot be a frame or Riesz basis for $L^2(\mathbb{R})$.

## Depends on

- [Zak transform and unitarity](zak-transform-and-unitarity.md)
- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)

## Proof depends on

- [Zak transform and unitarity](zak-transform-and-unitarity.md)
- [Countable frame in a Hilbert space](hilbert-space-frame.md)

## Sources

- A. J. E. M. Janssen, *Bargmann transform, Zak transform, and coherent states*, J. Math. Phys. 23 (1982), 720–731, §2, [doi:10.1063/1.525426](https://doi.org/10.1063/1.525426).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 8, §8.2, Lemma 8.2.1 and §8.3, Theorem 8.3.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
