# Modulation rule for the Fourier transform

For any $f : \mathbb{R} \to \mathbb{C}$ (integrability is not needed for the Bochner-integral identity) and $a, \xi \in \mathbb{R}$, the Fourier transform $\hat g(\xi) = \int e^{-2\pi i t\xi} g(t)\,dt$ of $g(t) = e^{2\pi i a t} f(t)$ satisfies $\hat g(\xi) = \hat f(\xi - a)$.

Here the Fourier transform is taken as Mathlib's totalized Bochner integral, which returns `0` when the integrand is not integrable, so no separate integrability hypothesis on `f` is needed.
