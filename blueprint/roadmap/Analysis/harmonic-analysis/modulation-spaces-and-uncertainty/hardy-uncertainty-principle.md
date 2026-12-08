# Hardy's uncertainty principle

A measurable function on $\mathbb{R}$ and its Fourier transform cannot both decay faster than matched Gaussians: under the unitary frequency normalization $\hat{f}(\omega) = \int_{\mathbb{R}} f(x) e^{-2\pi i x \omega}\,dx$, simultaneous Gaussian bounds with exponents $\pi a$ and $\pi b$ force $f = 0$ whenever $ab > 1$.

Let $a, b, C > 0$, and let $f \colon \mathbb{R} \to \mathbb{C}$ be measurable such that

$$
|f(x)| \le C\,e^{-\pi a x^2} \quad \text{for a.e. } x \in \mathbb{R}, \qquad |\hat{f}(\omega)| \le C\,e^{-\pi b \omega^2} \quad \text{for a.e. } \omega \in \mathbb{R}.
$$

Note that the first bound automatically implies $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, so $\hat{f}$ is continuous and the second bound holds everywhere. Then the following trichotomy holds:

1. If $ab > 1$, then $f(x) = 0$ for almost every $x \in \mathbb{R}$.
2. If $ab = 1$, then there exists a constant $c \in \mathbb{C}$ such that $f(x) = c\,e^{-\pi a x^2}$ for almost every $x \in \mathbb{R}$.
3. If $ab < 1$, then the space of functions satisfying both bounds is infinite-dimensional (for instance, it contains every finite linear combination of rescaled Hermite functions $P(x) e^{-\pi \gamma x^2}$ with $a < \gamma < b^{-1}$).

The proof reduces by dilation to $a = b \ge 1$, extends $\hat{f}$ to an entire function of order $2$ via the Gaussian decay of $f$, and applies the Phragmén–Lindelöf principle to $z \mapsto e^{\pi z^2} \hat{f}(z)$ on quadrants of $\mathbb{C}$ to conclude constancy when $a = b = 1$ and vanishing when $a = b > 1$.

## Depends on

- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- G. H. Hardy, *A theorem concerning Fourier transforms*, J. London Math. Soc. s1-8 (1933), 227–231, [doi:10.1112/jlms/s1-8.3.227](https://doi.org/10.1112/jlms/s1-8.3.227).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 2, §2.2, Theorem 2.2.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
