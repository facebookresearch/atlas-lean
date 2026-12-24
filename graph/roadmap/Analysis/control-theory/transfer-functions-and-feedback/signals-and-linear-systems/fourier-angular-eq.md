# Angular and hertz Fourier transforms agree

For any $f : \mathbb{R} \to \mathbb{C}$ (integrability is not needed for the Bochner-integral identity) and every $\omega \in \mathbb{R}$, the angular-frequency transform $\int e^{-i\omega t} f(t)\,dt$ equals the hertz-convention Fourier transform $\hat f(\xi) = \int e^{-2\pi i t\xi} f(t)\,dt$ at $\xi = \omega/(2\pi)$.

Here the Fourier transform is taken as Mathlib's totalized Bochner integral, which returns `0` when the integrand is not integrable, so no separate integrability hypothesis on `f` is needed.
