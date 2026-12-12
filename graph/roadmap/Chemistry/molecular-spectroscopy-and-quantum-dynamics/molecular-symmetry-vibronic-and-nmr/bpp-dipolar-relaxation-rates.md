# Bloembergen-Purcell-Pound Dipolar Relaxation

For a pair of like spins-1/2 at fixed distance undergoing isotropic rotational diffusion, $T_1$ and $T_2$ are explicit combinations of a Lorentzian spectral density; $T_1=T_2$ in extreme narrowing and $T_1$ is minimal at a unique value $\omega_0\tau_c\approx0.6158$.

Let two spins-1/2 with gyromagnetic ratio $\gamma$ and Larmor frequency $\omega_0>0$ be at fixed distance $r>0$, relaxing only through their dipolar coupling modulated by isotropic rotational diffusion with correlation time $\tau_c>0$, in the weak-coupling high-temperature regime. With $j(\omega)=\tau_c/(1+\omega^2\tau_c^2)$ and

$$
K=\frac{3}{10}\left(\frac{\mu_0}{4\pi}\right)^2\frac{\gamma^4\hbar^2}{r^6},
$$

the longitudinal and transverse relaxation rates are

$$
\frac1{T_1}=K\left[j(\omega_0)+4j(2\omega_0)\right],\qquad \frac1{T_2}=\frac K2\left[3j(0)+5j(\omega_0)+2j(2\omega_0)\right].
$$

Consequently: (i) $T_1/T_2\to1$ as $\omega_0\tau_c\to0$, both rates tending to $5K\tau_c$ to leading order; (ii) $T_2\le T_1$ for all $\tau_c>0$; (iii) for fixed $\omega_0$, $\tau_c\mapsto 1/T_1$ attains its global maximum (so $T_1$ its minimum) exactly at $\omega_0\tau_c=\sqrt{u_*}$, where $u_*$ is the unique positive root of $32u^3+20u^2+u-5=0$, giving $\omega_0\tau_c\approx0.6158$.

## Context

The BPP formulas founded the quantitative use of NMR relaxation to measure molecular motion and remain the reference model for spectral-density analysis.

## Depends on

None.

## Proof depends on

- [Solomon Cross-Relaxation Equations and NOE Bounds](solomon-equations-noe-bounds.md)

## Expansion

For like spins the total longitudinal magnetization $I_z+S_z$ obeys the sum of the Solomon equations and decays with rate $\rho+\sigma=\tfrac{3b^2}{10}[j(\omega_0)+4j(2\omega_0)]$, $b=\tfrac{\mu_0}{4\pi}\gamma^2\hbar/r^3$, which is $1/T_1$. The transverse rate follows from the same second-order theory applied to $I_x+S_x$, where the secular term contributes $j(0)$. Item (ii) reduces to $3j(0)+5j(\omega_0)+2j(2\omega_0)\ge2j(\omega_0)+8j(2\omega_0)$, true since $j(0)\ge j(\omega_0)\ge j(2\omega_0)$. Item (iii) sets the derivative of $x/(1+x^2)+4x/(1+4x^2)$ to zero, which with $u=x^2$ is $5-u-20u^2-32u^3=0$; Descartes' rule gives one positive root and the function vanishes at $0$ and $\infty$. Prerequisites are the dipolar transition probabilities and Lorentzian correlation functions of rank-two spherical harmonics under rotational diffusion.

## Sources

- N. Bloembergen, E. M. Purcell, R. V. Pound, Relaxation Effects in Nuclear Magnetic Resonance Absorption, Phys. Rev. 73, 679-712 (1948), [doi:10.1103/PhysRev.73.679](https://doi.org/10.1103/PhysRev.73.679)
