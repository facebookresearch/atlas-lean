# Conjugate symmetry of the Fourier transform of a real signal

For any real-valued $f : \mathbb{R} \to \mathbb{R}$ (integrability is not needed for the Bochner-integral identity), its Fourier transform $\hat f(\xi) = \int e^{-2\pi i t\xi} f(t)\,dt$ satisfies $\hat f(-\xi) = \overline{\hat f(\xi)}$ for every $\xi \in \mathbb{R}$.

Here the Fourier transform is taken as Mathlib's totalized Bochner integral, which returns `0` when the integrand is not integrable, so no separate integrability hypothesis on `f` is needed.
