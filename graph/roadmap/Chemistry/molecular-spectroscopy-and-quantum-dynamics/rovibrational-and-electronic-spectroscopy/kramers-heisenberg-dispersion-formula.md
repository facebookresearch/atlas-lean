# Kramers-Heisenberg Dispersion Formula

In second-order perturbation theory for a molecule coupled to the quantized radiation field in the electric-dipole approximation, the amplitude for scattering a photon while the molecule goes from one state to another is a sum over intermediate states with two resonance denominators.

Let a molecule have stationary states $|n\rangle$ with energies $E_n$ (a complete set, continuum included) and electric dipole operator $\mathbf d$, interacting with the quantized field through $-\mathbf d \cdot \mathbf E$ in the electric-dipole (long-wavelength) approximation. Consider scattering of an incident photon of angular frequency $\omega > 0$ and unit polarization $\mathbf e$ into a photon of angular frequency $\omega'$ and polarization $\mathbf e'$, with the molecule going from $|i\rangle$ to $|f\rangle$ and energy conservation $\hbar\omega' = \hbar\omega - (E_f - E_i) > 0$. Assume $E_n - E_i \ne \hbar\omega$ and $E_n - E_i \ne -\hbar\omega'$ for all $n$ (off resonance). Then to second order the scattering amplitude is proportional to $\mathbf e'^{\ast}\cdot\boldsymbol\alpha_{fi}\cdot\mathbf e$, where the transition polarizability tensor is

$$
(\alpha_{\rho\sigma})_{fi} = \sum_n\left[\frac{\langle f|d_\rho|n\rangle\langle n|d_\sigma|i\rangle}{E_n - E_i - \hbar\omega} + \frac{\langle f|d_\sigma|n\rangle\langle n|d_\rho|i\rangle}{E_n - E_i + \hbar\omega'}\right],
$$

and the differential cross section (Gaussian units) is

$$
\frac{d\sigma}{d\Omega} = \frac{\omega\,\omega'^3}{c^4}\left|\mathbf e'^{\ast}\cdot\boldsymbol\alpha_{fi}\cdot\mathbf e\right|^2 .
$$

For $f = i$ (Rayleigh scattering, $\omega' = \omega$) with real states, the symmetric part of $\boldsymbol\alpha_{ii}$ is the dynamic polarizability $\alpha_{\rho\sigma}(\omega) = \sum_n \frac{2(E_n - E_i)\,\langle i|d_\rho|n\rangle\langle n|d_\sigma|i\rangle}{(E_n - E_i)^2 - \hbar^2\omega^2}$; for $f \ne i$ it is the Raman transition polarizability.

## Context

The Kramers-Heisenberg formula is the foundation of the quantum theory of light scattering, unifying Rayleigh, Raman, and resonance Raman scattering. Its sum-over-states structure underlies polarizability calculations and Placzek's theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

The second-order transition amplitude between $|i;\mathbf k\mathbf e\rangle$ and $|f;\mathbf k'\mathbf e'\rangle$ has two time orderings: absorption of the incident photon before emission, with intermediate energy denominator $E_i + \hbar\omega - E_n$, and emission before absorption, with denominator $E_i - \hbar\omega' - E_n$; the field matrix elements contribute factors $\sqrt{\omega}$ and $\sqrt{\omega'}$. Fermi's golden rule with the density of final photon states, proportional to $\omega'^2$, and division by the incident flux give the cross section. The Rayleigh form follows by combining the two terms using $\langle i|d_\sigma|n\rangle\langle n|d_\rho|i\rangle$ real and symmetric in $\rho, \sigma$. Prerequisites: quantization of the transverse electromagnetic field and its mode sums, the multipolar (length-gauge) dipole interaction, second-order time-dependent perturbation theory with Fermi's golden rule, and convergence of the sum over a complete set including continuum states.

## Sources

- H. A. Kramers, W. Heisenberg, Uber die Streuung von Strahlung durch Atome, Z. Phys. 31, 681-708 (1925), [doi:10.1007/BF02980624](https://doi.org/10.1007/BF02980624)
