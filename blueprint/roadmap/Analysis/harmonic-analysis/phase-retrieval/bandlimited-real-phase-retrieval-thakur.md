# Thakur's sampling theorem for real bandlimited phase retrieval

Every real-valued bandlimited function in the Paley–Wiener space $\mathrm{PW}_\Omega$ is uniquely determined up to a global sign by its unsigned samples taken at twice the classical Nyquist sampling rate, illustrating how analyticity and real-valuedness recover phase from discrete samples.

Let $\Omega > 0$, and let $\mathrm{PW}_\Omega(\mathbb{R}) = \{f \in L^2(\mathbb{R}) : \operatorname{supp}(\hat{f}) \subseteq [-\Omega, \Omega]\}$ denote the Paley–Wiener space of functions bandlimited to $[-\Omega, \Omega]$ (under $\hat{f}(\omega) = \int_{\mathbb{R}} f(t) e^{-2\pi i t \omega}\,dt$, whose classical Nyquist sampling rate is $2\Omega$, i.e., sample spacing $1 / (2\Omega)$).

If $f, g \in \mathrm{PW}_\Omega(\mathbb{R})$ are **real-valued** on $\mathbb{R}$ and satisfy

$$
\left| f\!\left(\frac{n}{4\Omega}\right) \right| = \left| g\!\left(\frac{n}{4\Omega}\right) \right| \qquad \text{for all } n \in \mathbb{Z},
$$

then either $f(t) = g(t)$ for all $t \in \mathbb{R}$ or $f(t) = -g(t)$ for all $t \in \mathbb{R}$.

The proof uses that $f^2$ and $g^2$ are bandlimited to $[-2\Omega, 2\Omega]$ (so $f^2(t) = g^2(t)$ for all $t \in \mathbb{R}$ by Nyquist–Shannon sampling at spacing $1 / (4\Omega)$), extends $f$ and $g$ to entire functions of exponential type $2\pi\Omega$ via the Paley–Wiener theorem, and concludes from $(f(z) - g(z))(f(z) + g(z)) = 0$ on $\mathbb{C}$ and the identity theorem for entire functions that $f = g$ or $f = -g$. Note that this argument fails for complex-valued functions in $\mathrm{PW}_\Omega(\mathbb{R})$, where Blaschke-factor zero flipping preserves $|f|$ on all of $\mathbb{R}$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)
- [Paley–Wiener theorem on a real vector space](../fourier-transform/paley-wiener-theorem-on-a-real-vector-space.md)

## Proof depends on

- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)
- [Paley–Wiener theorem on a real vector space](../fourier-transform/paley-wiener-theorem-on-a-real-vector-space.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)

## Sources

- G. Thakur, *Reconstruction of bandlimited functions from unsigned samples*, J. Fourier Anal. Appl. 17 (2011), 720–732, Theorem 1, [doi:10.1007/s00041-010-9144-3](https://doi.org/10.1007/s00041-010-9144-3).
