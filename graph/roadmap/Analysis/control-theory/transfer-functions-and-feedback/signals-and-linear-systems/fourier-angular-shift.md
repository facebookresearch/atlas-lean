# Time-shift rule for the angular Fourier transform

For any $f : \mathbb{R} \to \mathbb{C}$ (integrability is not needed for the Bochner-integral identity) and $a, \omega \in \mathbb{R}$, the angular-frequency transform $\int e^{-i\omega t} f(t)\,dt$ of the delayed signal $t \mapsto f(t - a)$ at $\omega$ is $e^{-ia\omega}$ times the transform of $f$ at $\omega$.

Here the Fourier transform is taken as Mathlib's totalized Bochner integral, which returns `0` when the integrand is not integrable, so no separate integrability hypothesis on `f` is needed.
