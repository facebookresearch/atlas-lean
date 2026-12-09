# Moyal orthogonality relation for the Short-Time Fourier Transform

For square-integrable signals and windows on $\mathbb{R}^d$, the Short-Time Fourier Transform maps $L^2(\mathbb{R}^d)$ into $L^2(\mathbb{R}^{2d})$ and satisfies Moyal's orthogonality identity, making $V_g$ an isometry whenever $\|g\|_{L^2(\mathbb{R}^d)} = 1$.

Let $f_1, f_2, g_1, g_2 \in L^2(\mathbb{R}^d)$ ($d \ge 1$). Then $V_{g_1} f_1, V_{g_2} f_2 \in L^2(\mathbb{R}^{2d})$ and

$$
\langle V_{g_1} f_1, V_{g_2} f_2 \rangle_{L^2(\mathbb{R}^{2d})} = \iint_{\mathbb{R}^{2d}} V_{g_1} f_1(x, \omega)\,\overline{V_{g_2} f_2(x, \omega)}\,dx\,d\omega = \langle f_1, f_2 \rangle_{L^2(\mathbb{R}^d)}\,\overline{\langle g_1, g_2 \rangle_{L^2(\mathbb{R}^d)}}.
$$

In particular, setting $f_1 = f_2 = f$ and $g_1 = g_2 = g$ yields the energy conservation identity

$$
\|V_g f\|_{L^2(\mathbb{R}^{2d})} = \|f\|_{L^2(\mathbb{R}^d)}\,\|g\|_{L^2(\mathbb{R}^d)}.
$$

Hence for any unit-norm window $g \in L^2(\mathbb{R}^d)$ with $\|g\|_{L^2(\mathbb{R}^d)} = 1$, the map $V_g \colon L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^{2d})$ is a linear isometry onto a closed subspace of $L^2(\mathbb{R}^{2d})$.

The identity is established first for Schwartz functions $f_1, f_2, g_1, g_2 \in \mathcal{S}(\mathbb{R}^d)$ by applying Plancherel's theorem in the frequency variable $\omega$ at fixed $x$ and then Fubini's theorem in $(t, x)$, and extends to all of $L^2(\mathbb{R}^d)$ by density and continuity.

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.2, Theorem 3.2.1 and Corollary 3.2.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Cambridge Philos. Soc. 45 (1949), 99–124, [doi:10.1017/S0305004100000487](https://doi.org/10.1017/S0305004100000487).
