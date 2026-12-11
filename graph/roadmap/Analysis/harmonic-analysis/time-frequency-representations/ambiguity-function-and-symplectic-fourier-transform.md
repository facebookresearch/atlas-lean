# Ambiguity function and symplectic Fourier duality

For $f, g \in L^2(\mathbb{R}^d)$, the cross-ambiguity function $A(f, g)$ is the symmetric-phase version of the Short-Time Fourier Transform; under the symplectic Fourier transform on $\mathbb{R}^{2d}$, the cross-Wigner distribution and cross-ambiguity function form a dual pair.

For $f, g \in L^2(\mathbb{R}^d)$ and $(x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$, define the cross-ambiguity function by

$$
A(f, g)(x, \omega) = \int_{\mathbb{R}^d} f\!\left(t + \frac{x}{2}\right)\overline{g\!\left(t - \frac{x}{2}\right)}\,e^{-2\pi i \langle t, \omega \rangle}\,dt = e^{\pi i \langle x, \omega \rangle} V_g f(x, \omega),
$$

and write $A f = A(f, f)$ for the radar ambiguity function of $f$. Define the symplectic Fourier transform $\mathcal{F}_{\sigma}$ on $L^1(\mathbb{R}^{2d})$ (extended unitarily to $L^2(\mathbb{R}^{2d})$) by

$$
(\mathcal{F}_{\sigma} F)(x, \omega) = \iint_{\mathbb{R}^{2d}} F(p, q)\,e^{-2\pi i (\langle p, \omega \rangle - \langle q, x \rangle)}\,dp\,dq.
$$

Then $\mathcal{F}_{\sigma}$ is a unitary involution on $L^2(\mathbb{R}^{2d})$ ($\mathcal{F}_{\sigma}^2 = I$) that exchanges the cross-Wigner distribution and cross-ambiguity function:

$$
\mathcal{F}_{\sigma}\bigl(W(f, g)\bigr) = A(f, g), \qquad \mathcal{F}_{\sigma}\bigl(A(f, g)\bigr) = W(f, g).
$$

Moreover, the spectrogram $|V_g f|^2 = |A(f, g)|^2$ satisfies the factorization identity $\mathcal{F}_{\sigma}(|V_g f|^2) = A(f, f)\,\overline{A(g, g)}$ in $L^2(\mathbb{R}^{2d})$ (and pointwise when $f, g \in L^2(\mathbb{R}^d)$).

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Cross-Wigner distribution](wigner-distribution.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Cross-Wigner distribution](wigner-distribution.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 4, §4.2 and §4.3, Lemma 4.3.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.4 and §1.8, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
