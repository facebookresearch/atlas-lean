# Wigner–Moyal formula and marginal identities

The cross-Wigner distribution satisfies Moyal's inner-product identity on $L^2(\mathbb{R}^{2d})$, and integrating $W(f, g)$ over frequency or time recovers the pointwise spatial or spectral correlation densities under $L^1$ regularity hypotheses.

Let $f_1, f_2, g_1, g_2 \in L^2(\mathbb{R}^d)$ ($d \ge 1$). Then Moyal's formula holds:

$$
\langle W(f_1, g_1), W(f_2, g_2) \rangle_{L^2(\mathbb{R}^{2d})} = \langle f_1, f_2 \rangle_{L^2(\mathbb{R}^d)}\,\overline{\langle g_1, g_2 \rangle_{L^2(\mathbb{R}^d)}}.
$$

In particular, $\|W(f, g)\|_{L^2(\mathbb{R}^{2d})} = \|f\|_2 \|g\|_2$, and $\langle W f, W g \rangle_{L^2(\mathbb{R}^{2d})} = |\langle f, g \rangle_{L^2(\mathbb{R}^d)}|^2$.

If in addition $f, g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ and $\hat{f}, \hat{g} \in L^1(\mathbb{R}^d)$ (for example, $f, g \in \mathcal{S}(\mathbb{R}^d)$), then for every $x \in \mathbb{R}^d$ and $\omega \in \mathbb{R}^d$ (with continuous representatives of $f, g$ given by Fourier inversion), the marginal identities hold:

$$
\int_{\mathbb{R}^d} W(f, g)(x, \omega)\,d\omega = f(x)\,\overline{g(x)}, \qquad \int_{\mathbb{R}^d} W(f, g)(x, \omega)\,dx = \hat{f}(\omega)\,\overline{\hat{g}(\omega)}.
$$

Consequently, when $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, $\hat{f} \in L^1(\mathbb{R}^d)$, and $W f \in L^1(\mathbb{R}^{2d})$, integrating the time marginal over $x$ via Fubini's theorem yields $\iint_{\mathbb{R}^{2d}} W f(x, \omega)\,dx\,d\omega = \|f\|_{L^2(\mathbb{R}^d)}^2$.

## Depends on

- [Cross-Wigner distribution](wigner-distribution.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Proof depends on

- [Cross-Wigner distribution](wigner-distribution.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Cambridge Philos. Soc. 45 (1949), 99–124, [doi:10.1017/S0305004100000487](https://doi.org/10.1017/S0305004100000487).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 4, §4.3, Proposition 4.3.2 and Theorem 4.3.5, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.8, Proposition 1.92, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
