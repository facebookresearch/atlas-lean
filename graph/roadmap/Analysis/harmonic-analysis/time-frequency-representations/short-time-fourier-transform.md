# Short-Time Fourier Transform

Given a nonzero window $g \in L^2(\mathbb{R}^d)$, the Short-Time Fourier Transform (STFT) maps a signal $f \in L^2(\mathbb{R}^d)$ to a uniformly continuous phase-space function $V_g f$ on $\mathbb{R}^{2d}$ measuring the local frequency content of $f$ near time $x$ and frequency $\omega$.

For $f, g \in L^2(\mathbb{R}^d)$ and $(x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$, the Short-Time Fourier Transform of $f$ with respect to the window $g$ is defined by

$$
V_g f(x, \omega) = \langle f, \pi(x, \omega) g \rangle_{L^2(\mathbb{R}^d)} = \int_{\mathbb{R}^d} f(t)\,\overline{g(t - x)}\,e^{-2\pi i \langle t, \omega \rangle}\,dt,
$$

where the inner product is linear in $f$ and conjugate-linear in $g$. Since $f \cdot \overline{T_x g} \in L^1(\mathbb{R}^d)$ by Cauchy–Schwarz, the integral converges absolutely at every $(x, \omega) \in \mathbb{R}^{2d}$ with the uniform bound

$$
|V_g f(x, \omega)| \le \|f\|_{L^2(\mathbb{R}^d)} \|g\|_{L^2(\mathbb{R}^d)}.
$$

Furthermore, $V_g f$ is uniformly continuous on $\mathbb{R}^{2d}$, vanishes at infinity ($V_g f \in C_0(\mathbb{R}^{2d})$), and satisfies the fundamental identity of time-frequency analysis relating time and frequency representations:

$$
V_g f(x, \omega) = e^{-2\pi i \langle x, \omega \rangle} V_{\hat{g}} \hat{f}(\omega, -x)
$$

for all $(x, \omega) \in \mathbb{R}^{2d}$, where $\hat{f} = \mathcal{F} f$ and $\hat{g} = \mathcal{F} g$. The nonnegative quantity $|V_g f(x, \omega)|^2$ is the spectrogram of $f$ with window $g$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)
- [Heisenberg commutation relations and Fourier intertwining](heisenberg-commutation-relations.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.1, Definition 3.1.1 and Lemma 3.1.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
