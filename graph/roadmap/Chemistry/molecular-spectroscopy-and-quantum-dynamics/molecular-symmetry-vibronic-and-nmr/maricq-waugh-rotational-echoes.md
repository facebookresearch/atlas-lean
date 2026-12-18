# Maricq-Waugh Rotational Echoes and Spinning Sidebands

If the spin Hamiltonian of a rotating sample commutes with itself at all times, the anisotropic evolution refocuses completely at every rotor period, and the spectrum is a centerband at the average frequency plus sidebands at multiples of the spinning frequency with intensities given by squared Fourier coefficients.

Let $H(t)$ be a Hermitian operator on a finite-dimensional spin space, continuous and periodic with period $T_R=2\pi/\omega_R$, $\omega_R>0$, and inhomogeneous: $[H(t),H(t')]=0$ for all $t,t'$ ($\hbar=1$). Then the propagator is $U(t)=\exp(-i\int_0^tH(s)\,ds)$ and, with $\bar H=\tfrac1{T_R}\int_0^{T_R}H$,

$$
U(nT_R)=e^{-inT_R\bar H}\qquad(n\in\mathbb N),
$$

so all dephasing caused by $H-\bar H$ is undone at $t=nT_R$ (rotational echoes). For a single spin with $H(t)=\omega(t)I_z$, $\omega$ real, continuous and $T_R$-periodic with mean $\omega_{\mathrm{iso}}$, write $\omega(t)=\omega_{\mathrm{iso}}+\dot\zeta(t)$ with $\zeta$ $T_R$-periodic and expand $e^{i\zeta(t)}=\sum_{k\in\mathbb Z}F_ke^{ik\omega_Rt}$, $\sum_k|F_k|^2=1$. For rotor phase offset $t_0$, the transverse signal is $s_{t_0}(t)=e^{i\omega_{\mathrm{iso}}t}e^{i(\zeta(t+t_0)-\zeta(t_0))}$, a sum of lines at $\omega_{\mathrm{iso}}+k\omega_R$, and averaging over $t_0$ uniformly in $[0,T_R)$ gives

$$
\frac1{T_R}\int_0^{T_R}s_{t_0}(t)\,dt_0=\sum_{k\in\mathbb Z}|F_k|^2\,e^{i(\omega_{\mathrm{iso}}+k\omega_R)t},
$$

so the sideband of order $k$ has nonnegative intensity $|F_k|^2$. Under magic-angle spinning of a secular chemical-shift interaction, $\omega_{\mathrm{iso}}$ is the isotropic shift.

## Context

The theorem explains why spinning sidebands are sharp and why rotational echoes appear for chemical-shift anisotropy and heteronuclear couplings, and it is the basis for extracting anisotropy tensors from sideband intensities.

## Depends on

- [Magic-Angle Spinning Averaging](magic-angle-spinning-averaging.md)

## Proof depends on

- [Magic-Angle Spinning Averaging](magic-angle-spinning-averaging.md)

## Expansion

Mutual commutativity makes the time-ordered exponential an ordinary exponential, and periodicity gives $\int_0^{nT_R}H=nT_R\bar H$. For one spin the signal is $\operatorname{tr}(I_+U^\dagger I_-U)$-type, reducing to the phase $\int_{t_0}^{t_0+t}\omega$; Fourier expansion of the periodic factor and the orthogonality $\tfrac1{T_R}\int_0^{T_R}e^{i(k-l)\omega_Rt_0}dt_0=\delta_{kl}$ give the averaged intensities. The magic-angle claim uses the averaging theorem to identify the mean of the anisotropic part as zero. For homogeneous (non-commuting) dipolar networks the stroboscopic exponent differs from $\bar H$ by Magnus corrections, so complete refocusing is not guaranteed. Prerequisites are Fourier series of continuous periodic functions (Parseval) and time-ordered exponentials of commuting families.

## Sources

- M. M. Maricq, J. S. Waugh, NMR in rotating solids, J. Chem. Phys. 70, 3300-3316 (1979), [doi:10.1063/1.437915](https://doi.org/10.1063/1.437915)
