# Modulation spaces

For exponents $1 \le p, q \le \infty$ and a moderate phase-space weight $m$, the modulation space $M^{p,q}_m(\mathbb{R}^d)$ consists of all tempered distributions whose Short-Time Fourier Transform belongs to the weighted mixed-norm space $L^{p,q}_m(\mathbb{R}^{2d})$, measuring time decay in $L^p$ and frequency decay in $L^q$.

Let $d \ge 1$, let $v \colon \mathbb{R}^{2d} \to (0, \infty)$ be a continuous submultiplicative weight of at most polynomial growth ($v(z_1 + z_2) \le v(z_1)v(z_2)$ and $v(z) \le C_0(1 + |z|)^s$ for some $C_0 > 0, s \ge 0$), and let $m \colon \mathbb{R}^{2d} \to (0, \infty)$ be $v$-moderate, meaning $m(z_1 + z_2) \le C v(z_1) m(z_2)$ for all $z_1, z_2 \in \mathbb{R}^{2d}$. Fix a nonzero window $g \in \mathcal{S}(\mathbb{R}^d)$ (canonically the Gaussian $\phi(t) = 2^{d/4} e^{-\pi \|t\|^2}$). For any tempered distribution $f \in \mathcal{S}'(\mathbb{R}^d)$, define $V_g f(x, \omega) = \langle f, \pi(x, \omega) g \rangle$ via the antilinear distributional pairing, which yields a continuous function of at most polynomial growth on $\mathbb{R}^{2d}$.

For $1 \le p, q < \infty$, the modulation space $M^{p,q}_m(\mathbb{R}^d)$ is the set of $f \in \mathcal{S}'(\mathbb{R}^d)$ for which

$$
\|f\|_{M^{p,q}_m} = \left( \int_{\mathbb{R}^d} \left( \int_{\mathbb{R}^d} |V_g f(x, \omega)|^p\,m(x, \omega)^p\,dx \right)^{q/p} d\omega \right)^{1/q} < \infty,
$$

with the usual essential-supremum modification when $p = \infty$ or $q = \infty$. When $m \equiv 1$, one writes $M^{p,q}(\mathbb{R}^d)$, and when $p = q$, one writes $M^p_m(\mathbb{R}^d)$ (so $M^1(\mathbb{R}^d) = S_0(\mathbb{R}^d)$ and $M^2(\mathbb{R}^d) = L^2(\mathbb{R}^d)$).

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Feichtinger algebra](feichtinger-algebra.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [The Gaussian is a Schwartz function](../../distributions/schwartz-space/gaussian-mem-schwartz.md)

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 11, §11.3, Definition 11.3.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
