# STFT inversion formula and reproducing-kernel range

Any signal $f \in L^2(\mathbb{R}^d)$ can be reconstructed from its Short-Time Fourier Transform $V_g f$ using any synthesis window $\gamma \in L^2(\mathbb{R}^d)$ with $\langle \gamma, g \rangle \ne 0$, and the range $V_g(L^2(\mathbb{R}^d))$ is a reproducing-kernel Hilbert subspace of $L^2(\mathbb{R}^{2d})$.

Let $g, \gamma \in L^2(\mathbb{R}^d)$ satisfy $\langle \gamma, g \rangle_{L^2(\mathbb{R}^d)} \ne 0$. Then for every $f \in L^2(\mathbb{R}^d)$, the vector-valued integral

$$
f = \frac{1}{\langle \gamma, g \rangle} \iint_{\mathbb{R}^{2d}} V_g f(x, \omega)\,\pi(x, \omega) \gamma\,dx\,d\omega
$$

holds in the weak (Pettis) sense: for every $h \in L^2(\mathbb{R}^d)$,

$$
\langle f, h \rangle_{L^2(\mathbb{R}^d)} = \frac{1}{\langle \gamma, g \rangle} \iint_{\mathbb{R}^{2d}} V_g f(x, \omega)\,\langle \pi(x, \omega) \gamma, h \rangle_{L^2(\mathbb{R}^d)}\,dx\,d\omega.
$$

Furthermore, the adjoint $V_\gamma^* \colon L^2(\mathbb{R}^{2d}) \to L^2(\mathbb{R}^d)$ satisfies $V_\gamma^* V_g = \langle \gamma, g \rangle I_{L^2(\mathbb{R}^d)}$. When $\|g\|_{L^2(\mathbb{R}^d)} = 1$, the orthogonal projection $P_g = V_g V_g^*$ of $L^2(\mathbb{R}^{2d})$ onto the closed range $V_g(L^2(\mathbb{R}^d))$ is the integral operator with reproducing kernel $K_g(z, w) = \langle \pi(w) g, \pi(z) g \rangle$, so $F \in L^2(\mathbb{R}^{2d})$ lies in $V_g(L^2(\mathbb{R}^d))$ if and only if $F(z) = \iint_{\mathbb{R}^{2d}} F(w)\,\langle \pi(w) g, \pi(z) g \rangle\,dw$ for almost every $z \in \mathbb{R}^{2d}$ (and for every $z \in \mathbb{R}^{2d}$ for its continuous representative).

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](stft-covariance-property.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)
- [Orthogonal projection onto a closed subspace](../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.2, Corollary 3.2.3 and Proposition 3.2.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
