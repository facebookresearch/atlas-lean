# Dunham Rovibrational Energy Series

The rovibrational levels of a diatomic molecule with a potential analytic at its minimum have an asymptotic double expansion in powers of the vibrational and rotational quantum numbers, whose Dunham coefficients are explicit functions of the potential's Taylor coefficients.

Let $\mu > 0$ be the reduced mass and let $V$ be a real potential on $(0, \infty)$ with a unique nondegenerate global minimum at $r_e > 0$, analytic near $r_e$, with $V(r) \to +\infty$ as $r \to 0^+$ and $\liminf_{r\to\infty} V(r) > V(r_e)$. Write $\xi = (r - r_e)/r_e$ and

$$
V(r) - V(r_e) = a_0 \xi^2 \left( 1 + a_1 \xi + a_2 \xi^2 + a_3 \xi^3 + \cdots \right), \qquad a_0 > 0 .
$$

Define (in energy units) $B_e = \hbar^2/(2\mu r_e^2)$, $\omega_e = 2\sqrt{a_0 B_e}$ and the small parameter $\kappa = 2B_e/\omega_e$. For integers $v, J \ge 0$ let $E(v,J)$ be the $(v+1)$-th eigenvalue, measured from $V(r_e)$, of the radial operator $-\frac{\hbar^2}{2\mu}\frac{d^2}{dr^2} + V(r) + \frac{\hbar^2 J(J+1)}{2\mu r^2}$ with Dirichlet condition at $0$. Then, for fixed $v, J$ and fixed $a_n$, as $\kappa \to 0$ the quantity $E(v,J)/\omega_e$ has an asymptotic expansion in integer powers of $\kappa$ whose coefficient of $\kappa^m$ is a polynomial in $v + \tfrac12$ and $J(J+1)$. Collecting terms gives the Dunham form

$$
E(v,J) \sim \sum_{l,j \ge 0} Y_{lj} \left(v + \tfrac12\right)^l \left[J(J+1)\right]^j ,
$$

where each $Y_{lj}$ is itself an asymptotic series in $\kappa$ whose leading terms are

$$
Y_{10} \approx \omega_e, \quad Y_{01} \approx B_e, \quad Y_{20} \approx \tfrac{3B_e}{2}\left(a_2 - \tfrac54 a_1^2\right), \quad Y_{11} \approx \frac{6B_e^2}{\omega_e}(1 + a_1), \quad Y_{02} \approx -\frac{4B_e^3}{\omega_e^2}, \quad Y_{00} \approx \frac{B_e}{8}\left(3a_2 - \tfrac74 a_1^2\right),
$$

with corrections of higher order in $\kappa$. The relation $Y_{02} \approx -4B_e^3/\omega_e^2$ is the Kratzer relation for the centrifugal distortion constant.

## Context

Dunham's expansion connects measured term values directly to the shape of the potential near equilibrium and justifies the standard spectroscopic constants $\omega_e$, $\omega_e x_e$, $B_e$, $\alpha_e$, $D_e$. It is the basis of isotopically combined fits of diatomic spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

Rescaling $\xi = \kappa^{1/2}\eta$ turns $H/\omega_e$ into the harmonic oscillator $\tfrac12(-d^2/d\eta^2 + \eta^2)$ plus polynomial perturbations in $\kappa^{1/2}\eta$, the centrifugal term contributing $\tfrac{\kappa}{2}J(J+1)(1+\kappa^{1/2}\eta)^{-2}$. Rayleigh-Schrodinger perturbation theory, justified as an asymptotic expansion for an isolated eigenvalue, gives the series; odd powers of $\kappa^{1/2}$ vanish by parity of oscillator matrix elements, and harmonic-oscillator matrix elements of $\eta^k$ are polynomials in $v+\tfrac12$. Dunham obtained the same coefficients from a higher-order WKB quantization condition. A check: the Morse potential has $a_1 = -c$, $a_2 = 7c^2/12$, so $Y_{00} = 0$ and $Y_{20} = -B_e c^2$, matching its exact spectrum. Prerequisites: asymptotic validity of Rayleigh-Schrodinger series for anharmonic oscillators with localization at the minimum, harmonic-oscillator moment formulas, and the bookkeeping that regroups the $\kappa$-series into the $Y_{lj}$.

## Sources

- J. L. Dunham, The Energy Levels of a Rotating Vibrator, Phys. Rev. 41, 721-731 (1932), [doi:10.1103/PhysRev.41.721](https://doi.org/10.1103/PhysRev.41.721)
