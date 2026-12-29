# Bochner–Riesz means at variable radius

Let $d\ge 2$ be an integer, $f$ a complex Schwartz function on $\mathbb R^d$ and $t,\alpha$ positive real numbers. Use Lebesgue measure and angular frequency, with the following forward transform of $f$ and inverse transform of an integrable $g\colon\mathbb R^d\to\mathbb C$:

$$
\widehat f(\xi)=\int_{\mathbb R^d} e^{-i x\cdot\xi}f(x)\,dx,\qquad
\mathcal F^{-1}g(x)=(2\pi)^{-d}\int_{\mathbb R^d}e^{i x\cdot\xi}g(\xi)\,d\xi.
$$

The Bochner–Riesz mean of order $\alpha$ and radius $t$ is the function

$$
\mathcal R_t^\alpha f=\mathcal F^{-1}[b_{\alpha,t}\widehat f],\qquad
b_{\alpha,t}(\xi)=\left(\max\left\{1-\frac{|\xi|^2}{t^2},0\right\}\right)^\alpha.
$$

Here $|\xi|$ is the Euclidean norm. The multiplier vanishes on the sphere as well as outside it. The inverse integral specifies the pointwise representative as the radius varies.

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Schwartz functions](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Angular Fourier integral](fourier-eq-integral.md)
- [Angular inverse Fourier integral](fourier-inv-eq-integral.md)

## Proof depends on

None; this is a definition.

## Sources

- Multiplier: Sanghyuk Lee, [*Square function estimates for the Bochner-Riesz means*](https://arxiv.org/abs/1708.01084v3), arXiv:1708.01084v3 (2018), §1 (not read; unverified).
- Normalisation here: `AngularFourier.multiplier` in `library/MathlibExt/Analysis/Fourier/AngularWaveMultipliers.lean`.
