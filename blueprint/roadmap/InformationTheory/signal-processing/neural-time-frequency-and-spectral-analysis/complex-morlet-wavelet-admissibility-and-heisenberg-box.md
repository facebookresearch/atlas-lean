# Complex Morlet wavelet admissibility and Heisenberg time-frequency scaling

Subtracting the Gaussian DC offset makes the complex Morlet wavelet strictly admissible with exact closed-form $L^2$ normalization, while its Gaussian-envelope atom saturates the Heisenberg uncertainty lower bound with constant-Q scaling.

**Theorem.** Fix a central angular frequency $\omega_0 > 0$.

1. **Exact zero-mean corrected complex Morlet wavelet:** Define $\kappa_{\omega_0} = e^{-\omega_0^2 / 2}$ and

$$
\psi_{\omega_0}(t) = c_{\omega_0}\,\pi^{-1/4}\,\bigl(e^{i\omega_0 t} - \kappa_{\omega_0}\bigr)\,e^{-t^2 / 2}, \qquad c_{\omega_0} = \bigl(1 + e^{-\omega_0^2} - 2 e^{-3\omega_0^2 / 4}\bigr)^{-1/2}.
$$

Then $1 + e^{-\omega_0^2} - 2 e^{-3\omega_0^2/4} > 0$ for all $\omega_0 > 0$, $\|\psi_{\omega_0}\|_{L^2(\mathbb{R})} = 1$, $\int_{\mathbb{R}} \psi_{\omega_0}(t)\,dt = \hat{\psi}_{\omega_0}(0) = 0$, its angular Fourier transform is $\hat{\psi}_{\omega_0}(\omega) = c_{\omega_0}\,\sqrt{2}\,\pi^{1/4}\bigl(e^{-(\omega - \omega_0)^2/2} - e^{-\omega_0^2/2} e^{-\omega^2/2}\bigr)$, and $\psi_{\omega_0}$ is strictly admissible ($0 < C_{\psi_{\omega_0}} < \infty$).

2. **Heisenberg optimality and constant-$Q$ boxes:** For the Gaussian-modulated atom $\phi_{\omega_0}(t) = \pi^{-1/4} e^{i\omega_0 t - t^2/2}$ (which differs from $\psi_{\omega_0}$ by $O(e^{-\omega_0^2/2})$, less than $10^{-7}$ for $\omega_0 \ge 6$), every dilated translate $\phi_{\omega_0, u, s}(t) = s^{-1/2}\phi_{\omega_0}((t - u)/s)$ ($u \in \mathbb{R}, s > 0$) has time center $u$, angular-frequency center $\omega_0 / s$, standard deviations

$$
\sigma_t(s) = \frac{s}{\sqrt{2}}, \qquad \sigma_\omega(s) = \frac{1}{\sqrt{2}\,s},
$$

constant quality factor $(\omega_0 / s) / \sigma_\omega(s) = \sqrt{2}\,\omega_0$, and achieves equality in the Heisenberg uncertainty inequality: $\sigma_t(s)\,\sigma_\omega(s) = \frac{1}{2}$ (equivalently $\sigma_t(s)\,\sigma_\xi(s) = \frac{1}{4\pi}$ in cycles per unit time).

**Proof sketch.** Standard Gaussian integrals give $\int_{\mathbb{R}} e^{i\omega_0 t - t^2/2}\,dt = \sqrt{2\pi} e^{-\omega_0^2/2} = \kappa_{\omega_0}\int_{\mathbb{R}} e^{-t^2/2}\,dt$, proving $\hat{\psi}_{\omega_0}(0) = 0$. Expanding $|e^{i\omega_0 t} - \kappa_{\omega_0}|^2 = 1 + \kappa_{\omega_0}^2 - 2\kappa_{\omega_0}\cos(\omega_0 t)$ against $\pi^{-1/2} e^{-t^2}$ gives $1 + e^{-\omega_0^2} - 2 e^{-3\omega_0^2/4} = (1 - e^{-\omega_0^2/2})^2 + 2e^{-\omega_0^2/2}(1 - e^{-\omega_0^2/4}) > 0$. Since $\hat{\psi}_{\omega_0}$ is smooth with $\hat{\psi}_{\omega_0}(0) = 0$ and Gaussian decay at $\pm\infty$, $|\hat{\psi}_{\omega_0}(\omega)|^2/|\omega| = O(|\omega|)$ near $0$, proving $C_{\psi_{\omega_0}} < \infty$. Part 2 follows from the second moment of the standard Gaussian density $\pi^{-1/2} e^{-t^2}$ ($\operatorname{Var} = 1/2$) in both time and angular frequency, saturating Heisenberg's inequality.

## Depends on

- [Continuous wavelet transform and Calderón admissibility](continuous-wavelet-transform-and-admissibility.md)
- [Heisenberg's uncertainty principle in Fourier form](../../../Analysis/harmonic-analysis/fourier-transform/heisenberg-uncertainty-principle/heisenberg-uncertainty-fourier.md)

## Proof depends on

- [Continuous wavelet transform and Calderón admissibility](continuous-wavelet-transform-and-admissibility.md)
- [Heisenberg's uncertainty principle in Fourier form](../../../Analysis/harmonic-analysis/fourier-transform/heisenberg-uncertainty-principle/heisenberg-uncertainty-fourier.md)

## Sources

- A. Grossmann and J. Morlet, "Decomposition of Hardy functions into square integrable wavelets of constant shape", *SIAM Journal on Mathematical Analysis* 15(4) (1984), 723–736, [doi:10.1137/0515056](https://doi.org/10.1137/0515056).
- S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press, 2009, Sections 4.2 and 4.3.3.
- M. X. Cohen, "A better way to define and describe Morlet wavelets for time-frequency analysis", *NeuroImage* 199 (2019), 81–86, [doi:10.1016/j.neuroimage.2019.05.048](https://doi.org/10.1016/j.neuroimage.2019.05.048).
