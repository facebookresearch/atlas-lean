# Solomon Cross-Relaxation Equations and NOE Bounds

For two dipolar-coupled spins-1/2, longitudinal magnetizations obey linear Solomon equations with auto- and cross-relaxation rates set by spectral densities; saturating one spin yields the Overhauser enhancement $\eta=(\gamma_S/\gamma_I)\sigma/\rho_I$, and for like spins $-1<\eta<1/2$.

Let spins $I,S$ (both spin-1/2, gyromagnetic ratios $\gamma_I,\gamma_S$, Larmor frequencies $\omega_I,\omega_S$) be at fixed distance $r>0$, relaxing only by their mutual dipolar coupling modulated by isotropic rotational diffusion with correlation time $\tau_c>0$, in the high-temperature, weak-coupling (Redfield) regime. With $b=\tfrac{\mu_0}{4\pi}\gamma_I\gamma_S\hbar/r^3$ and $j(\omega)=\tau_c/(1+\omega^2\tau_c^2)$,

$$
\frac{dI_z}{dt}=-\rho_I(I_z-I_0)-\sigma(S_z-S_0),\qquad \frac{dS_z}{dt}=-\sigma(I_z-I_0)-\rho_S(S_z-S_0),
$$

$$
\rho_I=\frac{b^2}{10}\left[j(\omega_I-\omega_S)+3j(\omega_I)+6j(\omega_I+\omega_S)\right],\qquad \sigma=\frac{b^2}{10}\left[6j(\omega_I+\omega_S)-j(\omega_I-\omega_S)\right],
$$

and $\rho_S$ is $\rho_I$ with $\omega_I$ replaced by $\omega_S$. Here $I_0,S_0$ are equilibrium values with $S_0/I_0=\gamma_S/\gamma_I$. If $S$ is held saturated ($S_z\equiv0$), the steady state is $I_z=I_0(1+\eta)$ with

$$
\eta=\frac{\gamma_S}{\gamma_I}\frac{\sigma}{\rho_I}.
$$

In extreme narrowing ($\tau_c\to0$ with frequencies fixed) $\eta\to\gamma_S/(2\gamma_I)$. For like spins ($\gamma_I=\gamma_S$, $\omega_I=\omega_S=\omega_0>0$, using $j(0)$ for the difference term) $\eta=(6j(2\omega_0)-j(0))/(j(0)+3j(\omega_0)+6j(2\omega_0))$ satisfies $-1<\eta<\tfrac12$ for all $\tau_c>0$, tends to $\tfrac12$ as $\tau_c\to0$ and to $-1$ as $\tau_c\to\infty$, and vanishes exactly at $\omega_0\tau_c=\sqrt5/2$.

## Context

The nuclear Overhauser effect converts dipolar cross-relaxation into measurable intensity changes and is the principal source of interproton distance restraints in NMR structure determination.

## Depends on

None.

## Proof depends on

None.

## Expansion

The rates come from the transition probabilities $W_0,W_1,W_2$ of the four-level system, computed from the rank-two dipolar operator with Fermi golden-rule spectral densities: $\rho_I=W_0+2W_1^I+W_2$ and $\sigma=W_2-W_0$. The steady state follows by setting $dI_z/dt=0$ with $S_z=0$ and using $S_0/I_0=\gamma_S/\gamma_I$ from the high-temperature Curie law. The like-spin bounds reduce to $6j(2\omega_0)<3j(0)+3j(\omega_0)$ and $12j(2\omega_0)+3j(\omega_0)>0$, true since $0<j(2\omega_0)<j(\omega_0)<j(0)$ for $\omega_0\tau_c>0$; the zero solves $6/(1+4x^2)=1$. Prerequisites are the second-order relaxation theory of a spin pair and the spherical-harmonic correlation function for isotropic rotational diffusion.

## Sources

- I. Solomon, Relaxation Processes in a System of Two Spins, Phys. Rev. 99, 559-565 (1955), [doi:10.1103/PhysRev.99.559](https://doi.org/10.1103/PhysRev.99.559)
