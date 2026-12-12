# Stern–Volmer fluorescence quenching

In the Stern–Volmer quenching model, pure collisional (dynamic) quenching obeys $F_0 / F = \tau_0 / \tau = 1 + k_q \tau_0 [Q]$, combined static and dynamic quenching yields $F_0 / F = (1 + k_q \tau_0 [Q])(1 + K_S [Q])$ with upward curvature within this product model iff both constants are positive, and the diffusion-controlled rate constant is $k_q = 4\pi a D N'$.

**Setting.** Work in the [Stern–Volmer fluorescence quenching model](stern-volmer-quenching-model.md) with radiative rate $k_f > 0$, nonradiative rate $k_{nr} \ge 0$, unquenched lifetime $\tau_0 = 1 / (k_f + k_{nr}) > 0$, free quencher concentration $[Q] \ge 0$, bimolecular quenching constant $k_q \ge 0$ (dynamic Stern–Volmer constant $K_{SV} = k_q \tau_0$), static association constant $K_S \ge 0$, and positive intensities $F_0, F > 0$.

**Theorem.**

1. *Dynamic quenching only ($K_S = 0$).* When $K_S = 0$,

    $$
    \frac{F_0}{F} = \frac{\tau_0}{\tau} = 1 + k_q \tau_0 [Q] = 1 + K_{SV} [Q].
    $$

2. *Combined static and dynamic quenching.* For arbitrary $k_q \ge 0$ and $K_S \ge 0$,

    $$
    \frac{F_0}{F} = \big(1 + k_q \tau_0 [Q]\big)\big(1 + K_S [Q]\big), \qquad \frac{\tau_0}{\tau} = 1 + k_q \tau_0 [Q].
    $$

    Within this product model, $F_0 / F$ as a function of $[Q]$ has strictly positive second derivative (upward curvature) if and only if both $k_q \tau_0 > 0$ and $K_S > 0$, and in that case $\tau_0 / \tau < F_0 / F$ for every $[Q] > 0$.

3. *Diffusion-controlled limit.* If every encounter quenches and encounters follow three-dimensional radial diffusion to an absorbing contact sphere of radius $a > 0$ (sum of molecular radii) with mutual diffusivity $D > 0$ (sum of diffusion coefficients), then converting the per-molecule rate constant $4\pi a D$ of [Smoluchowski's steady radial current](../../../biophysics/diffusion-and-molecular-motors/diffusion-limited-rate/current-eq-smoluchowski.md) to molar units gives

    $$
    k_q = 4\pi a D N',
    $$

    where $N' = N_A / 1000$ is the number of molecules per millimole (for $a$ in $\mathrm{cm}$ and $D$ in $\mathrm{cm}^2\,\mathrm{s}^{-1}$, giving $k_q$ in $\mathrm{M}^{-1}\,\mathrm{s}^{-1}$; equivalently $k_q = 4\pi a D N_A$ in $\mathrm{m}^3\,\mathrm{mol}^{-1}\,\mathrm{s}^{-1}$ in SI units).

## Depends on

- [Stern–Volmer fluorescence quenching model](stern-volmer-quenching-model.md)
- [Smoluchowski's steady radial current](../../../biophysics/diffusion-and-molecular-motors/diffusion-limited-rate/current-eq-smoluchowski.md)

## Proof depends on

- [Stern–Volmer fluorescence quenching model](stern-volmer-quenching-model.md)
- [Branching of competing first-order decay channels](../../../../Chemistry/quantum-chemistry-and-spectroscopy/photophysics-of-molecular-emitters/branching-of-competing-decay-channels.md)
- [Smoluchowski's steady radial current](../../../biophysics/diffusion-and-molecular-motors/diffusion-limited-rate/current-eq-smoluchowski.md)

## Sources

- J. R. Lakowicz and G. Weber, "Quenching of fluorescence by oxygen. A probe for structural fluctuations in macromolecules", *Biochemistry* 12(21) (1973), 4161–4170, <https://doi.org/10.1021/bi00745a020> (PMC6959846): section "Experimental Procedures" ($F_0 / F = 1 + k_+^* \tau_0 [O_2]$, $K = k_+^* \tau_0$, diffusion-controlled $k_+^* = 4\pi a D N'$, combined static–dynamic $F_0 / F = (1 + k_+^* \tau_0 [O_2])(1 + K_s [O_2])$, equivalence $F_0 / F = \tau_0 / \tau$ for pure dynamic quenching, and upward curvature with $\tau_0 / \tau < F_0 / F$ when static quenching is present).
- Providence College CHM 331 *Advanced Analytical Chemistry 1* (course lecture notes, page modified 2020-08-22), Section 10.3.4 "The Fluorescence Lifetime and Quenching" (<https://chem.libretexts.org/Courses/Providence_College/CHM_331_Advanced_Analytical_Chemistry_1/10:_Molecular_Luminescence_Spectrometry/10.03:_Applications_of_Photoluminescence_Methods/10.3.04:_The_Fluorescence_Lifetime_and_Quenching>): collisional Stern–Volmer relation $F_0 / F = \tau_0 / \tau = 1 + K [Q]$.
- S. E. Braslavsky, "Glossary of terms used in photochemistry, 3rd edition (IUPAC Recommendations 2006)", *Pure and Applied Chemistry* 79(3) (2007), 293–465, <https://doi.org/10.1351/pac200779030293>: entry "Stern–Volmer kinetic relationships" (pp. 429–430, Eqs. (1), (2), and (4)).
