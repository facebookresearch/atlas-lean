# Pake Dipolar Powder Lineshape

An isolated pair of like spin-1/2 nuclei in a powder gives a doublet lineshape that is the sum of two mirror-image inverse-square-root densities, with integrable singularities at $\omega_0\pm\tfrac34D$ and edges at $\omega_0\pm\tfrac32D$, where $D$ determines the internuclear distance exactly.

Let two spins-1/2 with gyromagnetic ratio $\gamma$ be at distance $r>0$, let $\theta$ be the angle between the internuclear vector and the static field, $\omega_0$ the Larmor frequency, and

$$
D=\frac{\mu_0}{4\pi}\frac{\gamma^2\hbar}{r^3}>0 .
$$

Under the secular dipolar Hamiltonian, the single-crystal spectrum consists of two equal-intensity lines at $\omega_0\pm\tfrac34D(3\cos^2\theta-1)$. Suppose $\cos\theta$ is uniformly distributed on $[-1,1]$ (isotropic powder) and write $\Delta=\omega-\omega_0$, $a=\tfrac34D$. Then the normalized powder lineshape is

$$
I(\Delta)=\frac1{4\sqrt3\,a}\left[\frac{\mathbf 1_{[-a,2a]}(\Delta)}{\sqrt{1+\Delta/a}}+\frac{\mathbf 1_{[-2a,a]}(\Delta)}{\sqrt{1-\Delta/a}}\right],\qquad \int_{\mathbb R}I(\Delta)\,d\Delta=1 .
$$

Thus $I$ is supported on $[-\tfrac32D,\tfrac32D]$, has integrable singularities exactly at $\Delta=\pm\tfrac34D$, and is symmetric about $\Delta=0$. The distance is recovered from the singularity separation $\tfrac32D$ by $r=\big(\tfrac{\mu_0}{4\pi}\gamma^2\hbar/D\big)^{1/3}$.

## Context

Pake's doublet was the first quantitative structural use of solid-state NMR, measuring the proton-proton distance in water of crystallization, and remains the template for dipolar distance determination.

## Depends on

None.

## Proof depends on

None.

## Expansion

Diagonalize the secular Hamiltonian on the triplet and singlet: $3I_{1z}I_{2z}-I_1\cdot I_2$ equals $\tfrac12$ on $|T_{\pm1}\rangle$ and $-1$ on $|T_0\rangle$, so the allowed transitions $T_{\pm1}\leftrightarrow T_0$ are at $\omega_0\pm\tfrac32DP_2(\cos\theta)$. With $u=\cos\theta$ uniform and $x=3u^2-1\in[-1,2]$, the change of variables gives the density $(2\sqrt3)^{-1}(1+x)^{-1/2}$ for $x$. Mapping $x$ to $\Delta=\pm ax$ and averaging the two lines with weight $\tfrac12$ yields $I$, and direct integration checks normalization. Prerequisites are the triplet-singlet decomposition of two spins-1/2, pushforward of measures under smooth maps, and the high-temperature equal-weight transition intensities.

## Sources

- G. E. Pake, Nuclear Resonance Absorption in Hydrated Crystals: Fine Structure of the Proton Line, J. Chem. Phys. 16, 327-336 (1948), [doi:10.1063/1.1746878](https://doi.org/10.1063/1.1746878)
