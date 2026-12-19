# Poisson reproduction for harmonic functions on smooth bounded domains

**Lemma (Lebl, §5.3, p. 165).** Let $n\ge 1$ be an integer and let $U\subseteq\mathbb{C}^n$ be a bounded domain with smooth boundary. Write $d\sigma$ for surface measure on $\partial U$. The Poisson kernel $P_U:U\times\partial U\to\mathbb{R}$ is the kernel for the harmonic Dirichlet problem: for each continuous $\varphi:\partial U\to\mathbb{R}$, the function

$$z\longmapsto\int_{\partial U}\varphi(\zeta)P_U(z,\zeta)\,d\sigma(\zeta)$$

is harmonic on $U$ for the real Laplacian on $\mathbb{C}^n\cong\mathbb{R}^{2n}$ and extends continuously to $\overline U$ with boundary values $\varphi$.

If $u:\overline U\to\mathbb{C}$ is continuous and its real and imaginary parts are harmonic on $U$, then for every $z\in U$,

$$u(z)=\int_{\partial U}u(\zeta)P_U(z,\zeta)\,d\sigma(\zeta).$$

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, p. 165, harmonic reproduction stated immediately after the Poisson integral formula.
