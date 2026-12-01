# The second-order divided difference of a holomorphic function is holomorphic

Let $\psi$ be holomorphic on an open set $\Omega$ of $\mathbb{C}$ containing $c$, and put

$$k(s) = \frac{\psi(s) - \psi(c) - \psi'(c)(s - c)}{(s - c)^2} \quad (s \ne c), \qquad k(c) = \frac{\psi''(c)}{2}.$$

Then $k$ is holomorphic on $\Omega$.

Here $k$ is `dslope (dslope ψ c) c`; the conjuncts are its holomorphy on $\Omega$, its value at $s \ne c$, and its value
`deriv (deriv ψ) c / 2` at $c$.

## Sources

- Mathlib, `Complex.differentiableOn_dslope` in `Mathlib/Analysis/Complex/RemovableSingularity.lean`, applied twice.
- Used for the residue evaluation in Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
