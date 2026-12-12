# Feichtinger algebra

Feichtinger's algebra $S_0(\mathbb{R}^d)$ is the Banach space of square-integrable functions whose Gaussian-window Short-Time Fourier Transform is integrable over phase space $\mathbb{R}^{2d}$; it is a Fourier-invariant, time-frequency shift-invariant Segal Banach algebra under both convolution and pointwise multiplication.

Let $d \ge 1$ and let $\phi(t) = 2^{d/4} e^{-\pi \|t\|^2}$ be the $L^2$-normalized Gaussian window. Feichtinger's algebra is defined by

$$
S_0(\mathbb{R}^d) = \bigl\{ f \in L^2(\mathbb{R}^d) : \|f\|_{S_0} = \|V_\phi f\|_{L^1(\mathbb{R}^{2d})} = \iint_{\mathbb{R}^{2d}} |V_\phi f(x, \omega)|\,dx\,d\omega < \infty \bigr\}.
$$

Replacing $\phi$ by any nonzero window $g \in S_0(\mathbb{R}^d)$ produces an equivalent norm on $S_0(\mathbb{R}^d)$. The space $(S_0(\mathbb{R}^d), \|\cdot\|_{S_0})$ is complete, isometrically invariant under every time-frequency shift $\pi(x, \omega)$ ($\|\pi(x, \omega) f\|_{S_0} = \|f\|_{S_0}$), isometrically invariant under the Fourier transform ($\|\mathcal{F} f\|_{S_0} = \|f\|_{S_0}$), and embeds continuously into $C_0(\mathbb{R}^d) \cap L^1(\mathbb{R}^d) \cap \mathcal{F} L^1(\mathbb{R}^d)$. Under both convolution and pointwise multiplication, $S_0(\mathbb{R}^d)$ is a Banach algebra up to a fixed constant depending only on the window normalization.

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [The Gaussian is a Schwartz function](../../distributions/schwartz-space/gaussian-mem-schwartz.md)

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)

## Sources

- H. G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981), 269–289, [doi:10.1007/BF01320058](https://doi.org/10.1007/BF01320058).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 12, §12.1, Proposition 12.1.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
